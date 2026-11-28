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
private def box27686_30_gram2548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2547_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_30_gram2548_run0 : Option (Grid 12) := box27686_30_gram2548_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2548_run0_eq : (box27686_30_gram2547_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_30_gram2548_run0 := by decide +kernel

private theorem box27686_30_gram2548_run : box27686_30_gram2547_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_30_gram2548_run0 :=
  box27686_30_gram2548_run0_eq

private def box27686_30_gram2548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2548_run0 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2548_left : Option (Grid 12) := box27686_30_gram2548_leftRows.map Grid.ofRows
private theorem box27686_30_gram2548_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2548_run0 0 0 3 7 (39405954205447) false = box27686_30_gram2548_left := by decide +kernel

private def box27686_30_gram2548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2548_run0 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2548_right : Option (Grid 12) := box27686_30_gram2548_rightRows.map Grid.ofRows
private theorem box27686_30_gram2548_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2548_run0 0 0 3 7 (39405954205447) true = box27686_30_gram2548_right := by decide +kernel

private def box27686_30_gram2549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2548_left.bind (run row27686Orientation.signs 2 0x21734371))).map Grid.toRows)
private def box27686_30_gram2549_run0 : Option (Grid 12) := box27686_30_gram2549_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2549_run0_eq : (box27686_30_gram2548_left.bind (run row27686Orientation.signs 2 0x21734371)) = box27686_30_gram2549_run0 := by decide +kernel

private theorem box27686_30_gram2549_run : box27686_30_gram2548_left.bind (run row27686Orientation.signs 2 0x21734371) = box27686_30_gram2549_run0 :=
  box27686_30_gram2549_run0_eq

private def box27686_30_gram2549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2549_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2549_left : Option (Grid 12) := box27686_30_gram2549_leftRows.map Grid.ofRows
private theorem box27686_30_gram2549_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2549_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2549_left := by decide +kernel

private def box27686_30_gram2549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2549_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2549_right : Option (Grid 12) := box27686_30_gram2549_rightRows.map Grid.ofRows
private theorem box27686_30_gram2549_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2549_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2549_right := by decide +kernel

private def box27686_30_gram2550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2549_left.bind (run row27686Orientation.signs 25 0x61a5a62161a581732173a621321061a5a273217387a1a621321061a5a62121734031321043a761a587a3a2732173a3713210))).map Grid.toRows)
private def box27686_30_gram2550_run0 : Option (Grid 12) := box27686_30_gram2550_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2550_run0_eq : (box27686_30_gram2549_left.bind (run row27686Orientation.signs 25 0x61a5a62161a581732173a621321061a5a273217387a1a621321061a5a62121734031321043a761a587a3a2732173a3713210)) = box27686_30_gram2550_run0 := by decide +kernel

private theorem box27686_30_gram2550_run : box27686_30_gram2549_left.bind (run row27686Orientation.signs 25 0x61a5a62161a581732173a621321061a5a273217387a1a621321061a5a62121734031321043a761a587a3a2732173a3713210) = box27686_30_gram2550_run0 :=
  box27686_30_gram2550_run0_eq

private def box27686_30_gram2550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2550_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2550_left : Option (Grid 12) := box27686_30_gram2550_leftRows.map Grid.ofRows
private theorem box27686_30_gram2550_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2550_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2550_left := by decide +kernel

private def box27686_30_gram2550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2550_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2550_right : Option (Grid 12) := box27686_30_gram2550_rightRows.map Grid.ofRows
private theorem box27686_30_gram2550_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2550_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2550_right := by decide +kernel

private def box27686_30_gram2551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2550_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b66375987396718671537197317621984084a787a380a381732173a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram2551_run0 : Option (Grid 12) := box27686_30_gram2551_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2551_run0_eq : (box27686_30_gram2550_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b66375987396718671537197317621984084a787a380a381732173a073914375a1a471a37143717031)) = box27686_30_gram2551_run0 := by decide +kernel

private theorem box27686_30_gram2551_run : box27686_30_gram2550_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b66375987396718671537197317621984084a787a380a381732173a073914375a1a471a37143717031) = box27686_30_gram2551_run0 :=
  box27686_30_gram2551_run0_eq

def box27686_30_gram2551 : Tree 12 := .close 24 0x63b996b8b39898b66375987396718671537197317621984084a787a380a381732173a073914375a1a471a37143717031
private theorem box27686_30_gram2551_checked : box27686_30_gram2551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2550_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2551_run (by decide +kernel)

private def box27686_30_gram2552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2550_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a381732173a07380739143904387a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_30_gram2552_run0 : Option (Grid 12) := box27686_30_gram2552_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2552_run0_eq : (box27686_30_gram2550_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a381732173a07380739143904387a175a1a471a371437170317621)) = box27686_30_gram2552_run0 := by decide +kernel

private def box27686_30_gram2552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2552_run0.bind (run row27686Orientation.signs 3 0x816281328261))).map Grid.toRows)
private def box27686_30_gram2552_run32 : Option (Grid 12) := box27686_30_gram2552_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2552_run32_eq : (box27686_30_gram2552_run0.bind (run row27686Orientation.signs 3 0x816281328261)) = box27686_30_gram2552_run32 := by decide +kernel

private theorem box27686_30_gram2552_run : box27686_30_gram2550_right.bind (run row27686Orientation.signs 35 0x81628132826186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a381732173a07380739143904387a175a1a471a371437170317621) = box27686_30_gram2552_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x81628132826186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a381732173a07380739143904387a175a1a471a371437170317621 box27686_30_gram2552_run0_eq (box27686_30_gram2552_run32_eq)

def box27686_30_gram2552 : Tree 12 := .close 35 0x81628132826186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a381732173a07380739143904387a175a1a471a371437170317621
private theorem box27686_30_gram2552_checked : box27686_30_gram2552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2550_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2552_run (by decide +kernel)

def box27686_30_gram2550 : Tree 12 := .split 25 0x61a5a62161a581732173a621321061a5a273217387a1a621321061a5a62121734031321043a761a587a3a2732173a3713210 1 7 (-46305293228487) box27686_30_gram2551 box27686_30_gram2552
private theorem box27686_30_gram2550_checked : box27686_30_gram2550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2549_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2550_run box27686_30_gram2550_left_eq box27686_30_gram2550_right_eq box27686_30_gram2551_checked box27686_30_gram2552_checked

private def box27686_30_gram2553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2549_right.bind (run row27686Orientation.signs 27 0xb38484a761a5a62161a5217387a1a6219140321061a58273817321734031a621321043a761a587a3a273217387a175a1a471a3713210))).map Grid.toRows)
private def box27686_30_gram2553_run0 : Option (Grid 12) := box27686_30_gram2553_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2553_run0_eq : (box27686_30_gram2549_right.bind (run row27686Orientation.signs 27 0xb38484a761a5a62161a5217387a1a6219140321061a58273817321734031a621321043a761a587a3a273217387a175a1a471a3713210)) = box27686_30_gram2553_run0 := by decide +kernel

private theorem box27686_30_gram2553_run : box27686_30_gram2549_right.bind (run row27686Orientation.signs 27 0xb38484a761a5a62161a5217387a1a6219140321061a58273817321734031a621321043a761a587a3a273217387a175a1a471a3713210) = box27686_30_gram2553_run0 :=
  box27686_30_gram2553_run0_eq

private def box27686_30_gram2553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2553_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2553_left : Option (Grid 12) := box27686_30_gram2553_leftRows.map Grid.ofRows
private theorem box27686_30_gram2553_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2553_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2553_left := by decide +kernel

private def box27686_30_gram2553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2553_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2553_right : Option (Grid 12) := box27686_30_gram2553_rightRows.map Grid.ofRows
private theorem box27686_30_gram2553_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2553_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2553_right := by decide +kernel

private def box27686_30_gram2554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2553_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b176b1756175b193b5738173b79287a196718621762192a09840914086b998b6b2966175b794b384b18492a390a38273817321738073967184717051973140318621762132a0a940984084a787a3a27381732173a0738073507391439043a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram2554_run0 : Option (Grid 12) := box27686_30_gram2554_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2554_run0_eq : (box27686_30_gram2553_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b176b1756175b193b5738173b79287a196718621762192a09840914086b998b6b2966175b794b384b18492a390a38273817321738073967184717051973140318621762132a0a940984084a787a3a27381732173a0738073507391439043a471a371537143717031)) = box27686_30_gram2554_run0 := by decide +kernel

private def box27686_30_gram2554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2554_run0.bind (run row27686Orientation.signs 23 0x61b8b19898b6b176b1756175b193b5738173b79287a196718621762192a09840914086b998b6b2966175b794b384))).map Grid.toRows)
private def box27686_30_gram2554_run32 : Option (Grid 12) := box27686_30_gram2554_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2554_run32_eq : (box27686_30_gram2554_run0.bind (run row27686Orientation.signs 23 0x61b8b19898b6b176b1756175b193b5738173b79287a196718621762192a09840914086b998b6b2966175b794b384)) = box27686_30_gram2554_run32 := by decide +kernel

private theorem box27686_30_gram2554_run : box27686_30_gram2553_left.bind (run row27686Orientation.signs 55 0x61b8b19898b6b176b1756175b193b5738173b79287a196718621762192a09840914086b998b6b2966175b794b384b18492a390a38273817321738073967184717051973140318621762132a0a940984084a787a3a27381732173a0738073507391439043a471a371537143717031) = box27686_30_gram2554_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x61b8b19898b6b176b1756175b193b5738173b79287a196718621762192a09840914086b998b6b2966175b794b384b18492a390a38273817321738073967184717051973140318621762132a0a940984084a787a3a27381732173a0738073507391439043a471a371537143717031 box27686_30_gram2554_run0_eq (box27686_30_gram2554_run32_eq)

def box27686_30_gram2554 : Tree 12 := .close 55 0x61b8b19898b6b176b1756175b193b5738173b79287a196718621762192a09840914086b998b6b2966175b794b384b18492a390a38273817321738073967184717051973140318621762132a0a940984084a787a3a27381732173a0738073507391439043a471a371537143717031
private theorem box27686_30_gram2554_checked : box27686_30_gram2554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2553_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2554_run (by decide +kernel)

private def box27686_30_gram2555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2553_right.bind (run row27686Orientation.signs 32 0x21b6b17661a5b1756175b265b794b593b193b283827352732173b342427197314231a6217621b490954091403210b2966175b065957490a3b083b5732173807350736072b162605287a182a1b781967154715371973150314031762192a032a0a9406175b794b38484a3b193527381732173a07350739143904387a175a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_30_gram2555_run0 : Option (Grid 12) := box27686_30_gram2555_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2555_run0_eq : (box27686_30_gram2553_right.bind (run row27686Orientation.signs 32 0x21b6b17661a5b1756175b265b794b593b193b283827352732173b342427197314231a6217621b490954091403210b2966175b065957490a3b083b5732173807350736072b162605287a182a1b781967154715371973150314031762192a032a0a9406175b794b38484a3b193527381732173a07350739143904387a175a1a471a37153714371973170317621)) = box27686_30_gram2555_run0 := by decide +kernel

private def box27686_30_gram2555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2555_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a5b1756175b265b794b593b193b283827352732173b342427197314231a6217621b490954091403210b2966175b065957490a3b083b5732173807350736072b162605287a182a1))).map Grid.toRows)
private def box27686_30_gram2555_run32 : Option (Grid 12) := box27686_30_gram2555_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2555_run32_eq : (box27686_30_gram2555_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a5b1756175b265b794b593b193b283827352732173b342427197314231a6217621b490954091403210b2966175b065957490a3b083b5732173807350736072b162605287a182a1)) = box27686_30_gram2555_run32 := by decide +kernel

private def box27686_30_gram2555_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2555_run32.bind (run row27686Orientation.signs 6 0x21b6b17661a5b1756175b265))).map Grid.toRows)
private def box27686_30_gram2555_run64 : Option (Grid 12) := box27686_30_gram2555_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2555_run64_eq : (box27686_30_gram2555_run32.bind (run row27686Orientation.signs 6 0x21b6b17661a5b1756175b265)) = box27686_30_gram2555_run64 := by decide +kernel

private theorem box27686_30_gram2555_run : box27686_30_gram2553_right.bind (run row27686Orientation.signs 70 0x21b6b17661a5b1756175b265b794b593b193b283827352732173b342427197314231a6217621b490954091403210b2966175b065957490a3b083b5732173807350736072b162605287a182a1b781967154715371973150314031762192a032a0a9406175b794b38484a3b193527381732173a07350739143904387a175a1a471a37153714371973170317621) = box27686_30_gram2555_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x21b6b17661a5b1756175b265b794b593b193b283827352732173b342427197314231a6217621b490954091403210b2966175b065957490a3b083b5732173807350736072b162605287a182a1b781967154715371973150314031762192a032a0a9406175b794b38484a3b193527381732173a07350739143904387a175a1a471a37153714371973170317621 box27686_30_gram2555_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x21b6b17661a5b1756175b265b794b593b193b283827352732173b342427197314231a6217621b490954091403210b2966175b065957490a3b083b5732173807350736072b162605287a182a1 box27686_30_gram2555_run32_eq (box27686_30_gram2555_run64_eq))

def box27686_30_gram2555 : Tree 12 := .close 70 0x21b6b17661a5b1756175b265b794b593b193b283827352732173b342427197314231a6217621b490954091403210b2966175b065957490a3b083b5732173807350736072b162605287a182a1b781967154715371973150314031762192a032a0a9406175b794b38484a3b193527381732173a07350739143904387a175a1a471a37153714371973170317621
private theorem box27686_30_gram2555_checked : box27686_30_gram2555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2553_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2555_run (by decide +kernel)

def box27686_30_gram2553 : Tree 12 := .split 27 0xb38484a761a5a62161a5217387a1a6219140321061a58273817321734031a621321043a761a587a3a273217387a175a1a471a3713210 1 7 (-46305293228487) box27686_30_gram2554 box27686_30_gram2555
private theorem box27686_30_gram2553_checked : box27686_30_gram2553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2549_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2553_run box27686_30_gram2553_left_eq box27686_30_gram2553_right_eq box27686_30_gram2554_checked box27686_30_gram2555_checked

def box27686_30_gram2549 : Tree 12 := .split 2 0x21734371 1 10 (136536296550634) box27686_30_gram2550 box27686_30_gram2553
private theorem box27686_30_gram2549_checked : box27686_30_gram2549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2548_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2549_run box27686_30_gram2549_left_eq box27686_30_gram2549_right_eq box27686_30_gram2550_checked box27686_30_gram2553_checked

private def box27686_30_gram2556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2548_right.bind (run row27686Orientation.signs 4 0x2173321021734371))).map Grid.toRows)
private def box27686_30_gram2556_run0 : Option (Grid 12) := box27686_30_gram2556_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2556_run0_eq : (box27686_30_gram2548_right.bind (run row27686Orientation.signs 4 0x2173321021734371)) = box27686_30_gram2556_run0 := by decide +kernel

private theorem box27686_30_gram2556_run : box27686_30_gram2548_right.bind (run row27686Orientation.signs 4 0x2173321021734371) = box27686_30_gram2556_run0 :=
  box27686_30_gram2556_run0_eq

private def box27686_30_gram2556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2556_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2556_left : Option (Grid 12) := box27686_30_gram2556_leftRows.map Grid.ofRows
private theorem box27686_30_gram2556_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2556_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2556_left := by decide +kernel

private def box27686_30_gram2556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2556_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2556_right : Option (Grid 12) := box27686_30_gram2556_rightRows.map Grid.ofRows
private theorem box27686_30_gram2556_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2556_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2556_right := by decide +kernel

private def box27686_30_gram2557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2556_left.bind (run row27686Orientation.signs 26 0x61a5a62161a58173217387a1a621321061a5a2732173a621321061a5a621817321734031321043a761a587a3a2732173a3713210))).map Grid.toRows)
private def box27686_30_gram2557_run0 : Option (Grid 12) := box27686_30_gram2557_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2557_run0_eq : (box27686_30_gram2556_left.bind (run row27686Orientation.signs 26 0x61a5a62161a58173217387a1a621321061a5a2732173a621321061a5a621817321734031321043a761a587a3a2732173a3713210)) = box27686_30_gram2557_run0 := by decide +kernel

private theorem box27686_30_gram2557_run : box27686_30_gram2556_left.bind (run row27686Orientation.signs 26 0x61a5a62161a58173217387a1a621321061a5a2732173a621321061a5a621817321734031321043a761a587a3a2732173a3713210) = box27686_30_gram2557_run0 :=
  box27686_30_gram2557_run0_eq

private def box27686_30_gram2557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2557_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2557_left : Option (Grid 12) := box27686_30_gram2557_leftRows.map Grid.ofRows
private theorem box27686_30_gram2557_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2557_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2557_left := by decide +kernel

private def box27686_30_gram2557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2557_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2557_right : Option (Grid 12) := box27686_30_gram2557_rightRows.map Grid.ofRows
private theorem box27686_30_gram2557_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2557_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2557_right := by decide +kernel

private def box27686_30_gram2558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2557_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a781a787a380a32173a07391439043a471a3714371))).map Grid.toRows)
private def box27686_30_gram2558_run0 : Option (Grid 12) := box27686_30_gram2558_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2558_run0_eq : (box27686_30_gram2557_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a781a787a380a32173a07391439043a471a3714371)) = box27686_30_gram2558_run0 := by decide +kernel

private theorem box27686_30_gram2558_run : box27686_30_gram2557_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a781a787a380a32173a07391439043a471a3714371) = box27686_30_gram2558_run0 :=
  box27686_30_gram2558_run0_eq

def box27686_30_gram2558 : Tree 12 := .close 19 0x96b898b698739671867197317621984084a781a787a380a32173a07391439043a471a3714371
private theorem box27686_30_gram2558_checked : box27686_30_gram2558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2557_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2558_run (by decide +kernel)

private def box27686_30_gram2559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2557_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b690a3807360529671867164719731503140317621a940984084a7617587a380a3527381732173a073807350739143904387a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_30_gram2559_run0 : Option (Grid 12) := box27686_30_gram2559_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2559_run0_eq : (box27686_30_gram2557_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b690a3807360529671867164719731503140317621a940984084a7617587a380a3527381732173a073807350739143904387a175a1a471a3715371437170317621)) = box27686_30_gram2559_run0 := by decide +kernel

private def box27686_30_gram2559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2559_run0.bind (run row27686Orientation.signs 5 0x6490648086b996b898b6))).map Grid.toRows)
private def box27686_30_gram2559_run32 : Option (Grid 12) := box27686_30_gram2559_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2559_run32_eq : (box27686_30_gram2559_run0.bind (run row27686Orientation.signs 5 0x6490648086b996b898b6)) = box27686_30_gram2559_run32 := by decide +kernel

private theorem box27686_30_gram2559_run : box27686_30_gram2557_right.bind (run row27686Orientation.signs 37 0x6490648086b996b898b690a3807360529671867164719731503140317621a940984084a7617587a380a3527381732173a073807350739143904387a175a1a471a3715371437170317621) = box27686_30_gram2559_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x6490648086b996b898b690a3807360529671867164719731503140317621a940984084a7617587a380a3527381732173a073807350739143904387a175a1a471a3715371437170317621 box27686_30_gram2559_run0_eq (box27686_30_gram2559_run32_eq)

def box27686_30_gram2559 : Tree 12 := .close 37 0x6490648086b996b898b690a3807360529671867164719731503140317621a940984084a7617587a380a3527381732173a073807350739143904387a175a1a471a3715371437170317621
private theorem box27686_30_gram2559_checked : box27686_30_gram2559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2557_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2559_run (by decide +kernel)

def box27686_30_gram2557 : Tree 12 := .split 26 0x61a5a62161a58173217387a1a621321061a5a2732173a621321061a5a621817321734031321043a761a587a3a2732173a3713210 1 7 (-46305293228487) box27686_30_gram2558 box27686_30_gram2559
private theorem box27686_30_gram2557_checked : box27686_30_gram2557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2556_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2557_run box27686_30_gram2557_left_eq box27686_30_gram2557_right_eq box27686_30_gram2558_checked box27686_30_gram2559_checked

private def box27686_30_gram2560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2556_right.bind (run row27686Orientation.signs 32 0x61a5a62161a58273217382a1a62132a061a5a27321735073a0517051a62132a0914061a5a2735073a051705187a132a08173507387a1a0517051507370515031a27381732173507353714031321043a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram2560_run0 : Option (Grid 12) := box27686_30_gram2560_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2560_run0_eq : (box27686_30_gram2556_right.bind (run row27686Orientation.signs 32 0x61a5a62161a58273217382a1a62132a061a5a27321735073a0517051a62132a0914061a5a2735073a051705187a132a08173507387a1a0517051507370515031a27381732173507353714031321043a787a387a175a1a471a371)) = box27686_30_gram2560_run0 := by decide +kernel

private def box27686_30_gram2560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2560_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a58273217382a1a62132a061a5a27321735073a051))).map Grid.toRows)
private def box27686_30_gram2560_run32 : Option (Grid 12) := box27686_30_gram2560_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2560_run32_eq : (box27686_30_gram2560_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a58273217382a1a62132a061a5a27321735073a051)) = box27686_30_gram2560_run32 := by decide +kernel

private theorem box27686_30_gram2560_run : box27686_30_gram2556_right.bind (run row27686Orientation.signs 45 0x61a5a62161a58273217382a1a62132a061a5a27321735073a0517051a62132a0914061a5a2735073a051705187a132a08173507387a1a0517051507370515031a27381732173507353714031321043a787a387a175a1a471a371) = box27686_30_gram2560_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a5a62161a58273217382a1a62132a061a5a27321735073a0517051a62132a0914061a5a2735073a051705187a132a08173507387a1a0517051507370515031a27381732173507353714031321043a787a387a175a1a471a371 box27686_30_gram2560_run0_eq (box27686_30_gram2560_run32_eq)

private def box27686_30_gram2560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2560_run32 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2560_left : Option (Grid 12) := box27686_30_gram2560_leftRows.map Grid.ofRows
private theorem box27686_30_gram2560_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2560_run32 0 0 1 7 (-46305293228487) false = box27686_30_gram2560_left := by decide +kernel

private def box27686_30_gram2560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2560_run32 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2560_right : Option (Grid 12) := box27686_30_gram2560_rightRows.map Grid.ofRows
private theorem box27686_30_gram2560_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2560_run32 0 0 1 7 (-46305293228487) true = box27686_30_gram2560_right := by decide +kernel

private def box27686_30_gram2561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2560_left.bind (run row27686Orientation.signs 32 0xb19898b681b6b186b17661a5b794b1939873817398a2b792b1628732967182619731a6218621762192a032a0a940914086b9b39898b6b296617592a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a380a3a27381732173a07380739143904375a1a471a37153714371705170317621))).map Grid.toRows)
private def box27686_30_gram2561_run0 : Option (Grid 12) := box27686_30_gram2561_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2561_run0_eq : (box27686_30_gram2560_left.bind (run row27686Orientation.signs 32 0xb19898b681b6b186b17661a5b794b1939873817398a2b792b1628732967182619731a6218621762192a032a0a940914086b9b39898b6b296617592a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a380a3a27381732173a07380739143904375a1a471a37153714371705170317621)) = box27686_30_gram2561_run0 := by decide +kernel

private def box27686_30_gram2561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2561_run0.bind (run row27686Orientation.signs 32 0xb19898b681b6b186b17661a5b794b1939873817398a2b792b1628732967182619731a6218621762192a032a0a940914086b9b39898b6b296617592a390a3a273827381732173))).map Grid.toRows)
private def box27686_30_gram2561_run32 : Option (Grid 12) := box27686_30_gram2561_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2561_run32_eq : (box27686_30_gram2561_run0.bind (run row27686Orientation.signs 32 0xb19898b681b6b186b17661a5b794b1939873817398a2b792b1628732967182619731a6218621762192a032a0a940914086b9b39898b6b296617592a390a3a273827381732173)) = box27686_30_gram2561_run32 := by decide +kernel

private def box27686_30_gram2561_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2561_run32.bind (run row27686Orientation.signs 3 0xb19898b681b6))).map Grid.toRows)
private def box27686_30_gram2561_run64 : Option (Grid 12) := box27686_30_gram2561_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2561_run64_eq : (box27686_30_gram2561_run32.bind (run row27686Orientation.signs 3 0xb19898b681b6)) = box27686_30_gram2561_run64 := by decide +kernel

private theorem box27686_30_gram2561_run : box27686_30_gram2560_left.bind (run row27686Orientation.signs 67 0xb19898b681b6b186b17661a5b794b1939873817398a2b792b1628732967182619731a6218621762192a032a0a940914086b9b39898b6b296617592a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a380a3a27381732173a07380739143904375a1a471a37153714371705170317621) = box27686_30_gram2561_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb19898b681b6b186b17661a5b794b1939873817398a2b792b1628732967182619731a6218621762192a032a0a940914086b9b39898b6b296617592a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a380a3a27381732173a07380739143904375a1a471a37153714371705170317621 box27686_30_gram2561_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb19898b681b6b186b17661a5b794b1939873817398a2b792b1628732967182619731a6218621762192a032a0a940914086b9b39898b6b296617592a390a3a273827381732173 box27686_30_gram2561_run32_eq (box27686_30_gram2561_run64_eq))

def box27686_30_gram2561 : Tree 12 := .close 67 0xb19898b681b6b186b17661a5b794b1939873817398a2b792b1628732967182619731a6218621762192a032a0a940914086b9b39898b6b296617592a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a380a3a27381732173a07380739143904375a1a471a37153714371705170317621
private theorem box27686_30_gram2561_checked : box27686_30_gram2561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2560_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2561_run (by decide +kernel)

private def box27686_30_gram2562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2560_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b1766175b19398a2b7928621762192a0a94086b998b6b29661a56175b794b38492a390a3a27382738173217398539543b16282a196715471537197314031a6218621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_30_gram2562_run0 : Option (Grid 12) := box27686_30_gram2562_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2562_run0_eq : (box27686_30_gram2560_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b1766175b19398a2b7928621762192a0a94086b998b6b29661a56175b794b38492a390a3a27382738173217398539543b16282a196715471537197314031a6218621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a1a471a37153714371973170317621)) = box27686_30_gram2562_run0 := by decide +kernel

private def box27686_30_gram2562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2562_run0.bind (run row27686Orientation.signs 28 0x61b8b19898b681b6b1766175b19398a2b7928621762192a0a94086b998b6b29661a56175b794b38492a390a3a27382738173217398539543))).map Grid.toRows)
private def box27686_30_gram2562_run32 : Option (Grid 12) := box27686_30_gram2562_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2562_run32_eq : (box27686_30_gram2562_run0.bind (run row27686Orientation.signs 28 0x61b8b19898b681b6b1766175b19398a2b7928621762192a0a94086b998b6b29661a56175b794b38492a390a3a27382738173217398539543)) = box27686_30_gram2562_run32 := by decide +kernel

private theorem box27686_30_gram2562_run : box27686_30_gram2560_right.bind (run row27686Orientation.signs 60 0x61b8b19898b681b6b1766175b19398a2b7928621762192a0a94086b998b6b29661a56175b794b38492a390a3a27382738173217398539543b16282a196715471537197314031a6218621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a1a471a37153714371973170317621) = box27686_30_gram2562_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x61b8b19898b681b6b1766175b19398a2b7928621762192a0a94086b998b6b29661a56175b794b38492a390a3a27382738173217398539543b16282a196715471537197314031a6218621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a1a471a37153714371973170317621 box27686_30_gram2562_run0_eq (box27686_30_gram2562_run32_eq)

def box27686_30_gram2562 : Tree 12 := .close 60 0x61b8b19898b681b6b1766175b19398a2b7928621762192a0a94086b998b6b29661a56175b794b38492a390a3a27382738173217398539543b16282a196715471537197314031a6218621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a1a471a37153714371973170317621
private theorem box27686_30_gram2562_checked : box27686_30_gram2562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2560_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2562_run (by decide +kernel)

def box27686_30_gram2560 : Tree 12 := .split 45 0x61a5a62161a58273217382a1a62132a061a5a27321735073a0517051a62132a0914061a5a2735073a051705187a132a08173507387a1a0517051507370515031a27381732173507353714031321043a787a387a175a1a471a371 1 7 (-46305293228487) box27686_30_gram2561 box27686_30_gram2562
private theorem box27686_30_gram2560_checked : box27686_30_gram2560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2556_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2560_run box27686_30_gram2560_left_eq box27686_30_gram2560_right_eq box27686_30_gram2561_checked box27686_30_gram2562_checked

def box27686_30_gram2556 : Tree 12 := .split 4 0x2173321021734371 1 10 (136536296550634) box27686_30_gram2557 box27686_30_gram2560
private theorem box27686_30_gram2556_checked : box27686_30_gram2556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2548_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2556_run box27686_30_gram2556_left_eq box27686_30_gram2556_right_eq box27686_30_gram2557_checked box27686_30_gram2560_checked

def box27686_30_gram2548 : Tree 12 := .split 3 0x43a7a471a371 3 7 (39405954205447) box27686_30_gram2549 box27686_30_gram2556
theorem box27686_30_gram2548_checked : box27686_30_gram2548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2547_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2548_run box27686_30_gram2548_left_eq box27686_30_gram2548_right_eq box27686_30_gram2549_checked box27686_30_gram2556_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
