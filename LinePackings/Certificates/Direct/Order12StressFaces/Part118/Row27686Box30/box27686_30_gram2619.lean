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
private def box27686_30_gram2619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2618_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371))).map Grid.toRows)
private def box27686_30_gram2619_run0 : Option (Grid 12) := box27686_30_gram2619_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2619_run0_eq : (box27686_30_gram2618_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371)) = box27686_30_gram2619_run0 := by decide +kernel

private theorem box27686_30_gram2619_run : box27686_30_gram2618_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371) = box27686_30_gram2619_run0 :=
  box27686_30_gram2619_run0_eq

private def box27686_30_gram2619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2619_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2619_left : Option (Grid 12) := box27686_30_gram2619_leftRows.map Grid.ofRows
private theorem box27686_30_gram2619_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2619_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2619_left := by decide +kernel

private def box27686_30_gram2619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2619_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2619_right : Option (Grid 12) := box27686_30_gram2619_rightRows.map Grid.ofRows
private theorem box27686_30_gram2619_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2619_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2619_right := by decide +kernel

private def box27686_30_gram2620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2619_left.bind (run row27686Orientation.signs 25 0x70515031a94098408493a983a0738073537170514031984084a7a67587a380a3a0738073507375a1a471a371637143717031))).map Grid.toRows)
private def box27686_30_gram2620_run0 : Option (Grid 12) := box27686_30_gram2620_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2620_run0_eq : (box27686_30_gram2619_left.bind (run row27686Orientation.signs 25 0x70515031a94098408493a983a0738073537170514031984084a7a67587a380a3a0738073507375a1a471a371637143717031)) = box27686_30_gram2620_run0 := by decide +kernel

private theorem box27686_30_gram2620_run : box27686_30_gram2619_left.bind (run row27686Orientation.signs 25 0x70515031a94098408493a983a0738073537170514031984084a7a67587a380a3a0738073507375a1a471a371637143717031) = box27686_30_gram2620_run0 :=
  box27686_30_gram2620_run0_eq

private def box27686_30_gram2620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2620_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2620_left : Option (Grid 12) := box27686_30_gram2620_leftRows.map Grid.ofRows
private theorem box27686_30_gram2620_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2620_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2620_left := by decide +kernel

private def box27686_30_gram2620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2620_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2620_right : Option (Grid 12) := box27686_30_gram2620_rightRows.map Grid.ofRows
private theorem box27686_30_gram2620_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2620_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2620_right := by decide +kernel

private def box27686_30_gram2621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2620_left.bind (run row27686Orientation.signs 32 0x87628732763276818261862186b963a996b898b661a5819396718261a62186217621984086b996b861a596718471a62186217621984061a581938273769287a18471a621984096b861a58193807387a18471a6218621984061a592a3819382738471a621a94098409740914061a59783a273817321738073a653904363528471403192a0327084a797a387a38493a983a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2621_run0 : Option (Grid 12) := box27686_30_gram2621_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2621_run0_eq : (box27686_30_gram2620_left.bind (run row27686Orientation.signs 32 0x87628732763276818261862186b963a996b898b661a5819396718261a62186217621984086b996b861a596718471a62186217621984061a581938273769287a18471a621984096b861a58193807387a18471a6218621984061a592a3819382738471a621a94098409740914061a59783a273817321738073a653904363528471403192a0327084a797a387a38493a983a2735273a07391436372a3715371437170313270)) = box27686_30_gram2621_run0 := by decide +kernel

private def box27686_30_gram2621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2621_run0.bind (run row27686Orientation.signs 32 0x87628732763276818261862186b963a996b898b661a5819396718261a62186217621984086b996b861a596718471a62186217621984061a581938273769287a18471a621984096b861a58193807387a18471a6218621984061a592a3819382738471a621))).map Grid.toRows)
private def box27686_30_gram2621_run32 : Option (Grid 12) := box27686_30_gram2621_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2621_run32_eq : (box27686_30_gram2621_run0.bind (run row27686Orientation.signs 32 0x87628732763276818261862186b963a996b898b661a5819396718261a62186217621984086b996b861a596718471a62186217621984061a581938273769287a18471a621984096b861a58193807387a18471a6218621984061a592a3819382738471a621)) = box27686_30_gram2621_run32 := by decide +kernel

private def box27686_30_gram2621_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2621_run32.bind (run row27686Orientation.signs 18 0x87628732763276818261862186b963a996b898b661a5819396718261a621862176219840))).map Grid.toRows)
private def box27686_30_gram2621_run64 : Option (Grid 12) := box27686_30_gram2621_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2621_run64_eq : (box27686_30_gram2621_run32.bind (run row27686Orientation.signs 18 0x87628732763276818261862186b963a996b898b661a5819396718261a621862176219840)) = box27686_30_gram2621_run64 := by decide +kernel

private theorem box27686_30_gram2621_run : box27686_30_gram2620_left.bind (run row27686Orientation.signs 82 0x87628732763276818261862186b963a996b898b661a5819396718261a62186217621984086b996b861a596718471a62186217621984061a581938273769287a18471a621984096b861a58193807387a18471a6218621984061a592a3819382738471a621a94098409740914061a59783a273817321738073a653904363528471403192a0327084a797a387a38493a983a2735273a07391436372a3715371437170313270) = box27686_30_gram2621_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x87628732763276818261862186b963a996b898b661a5819396718261a62186217621984086b996b861a596718471a62186217621984061a581938273769287a18471a621984096b861a58193807387a18471a6218621984061a592a3819382738471a621a94098409740914061a59783a273817321738073a653904363528471403192a0327084a797a387a38493a983a2735273a07391436372a3715371437170313270 box27686_30_gram2621_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x87628732763276818261862186b963a996b898b661a5819396718261a62186217621984086b996b861a596718471a62186217621984061a581938273769287a18471a621984096b861a58193807387a18471a6218621984061a592a3819382738471a621 box27686_30_gram2621_run32_eq (box27686_30_gram2621_run64_eq))

def box27686_30_gram2621 : Tree 12 := .close 82 0x87628732763276818261862186b963a996b898b661a5819396718261a62186217621984086b996b861a596718471a62186217621984061a581938273769287a18471a621984096b861a58193807387a18471a6218621984061a592a3819382738471a621a94098409740914061a59783a273817321738073a653904363528471403192a0327084a797a387a38493a983a2735273a07391436372a3715371437170313270
private theorem box27686_30_gram2621_checked : box27686_30_gram2621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2620_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2621_run (by decide +kernel)

private def box27686_30_gram2622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2620_right.bind (run row27686Orientation.signs 26 0x847161a58193a653635298409140a27352732173807384714031327084a787a38493914390436372a37163715371437170313270))).map Grid.toRows)
private def box27686_30_gram2622_run0 : Option (Grid 12) := box27686_30_gram2622_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2622_run0_eq : (box27686_30_gram2620_right.bind (run row27686Orientation.signs 26 0x847161a58193a653635298409140a27352732173807384714031327084a787a38493914390436372a37163715371437170313270)) = box27686_30_gram2622_run0 := by decide +kernel

private theorem box27686_30_gram2622_run : box27686_30_gram2620_right.bind (run row27686Orientation.signs 26 0x847161a58193a653635298409140a27352732173807384714031327084a787a38493914390436372a37163715371437170313270) = box27686_30_gram2622_run0 :=
  box27686_30_gram2622_run0_eq

private def box27686_30_gram2622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2622_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2622_left : Option (Grid 12) := box27686_30_gram2622_leftRows.map Grid.ofRows
private theorem box27686_30_gram2622_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2622_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2622_left := by decide +kernel

private def box27686_30_gram2622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2622_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2622_right : Option (Grid 12) := box27686_30_gram2622_rightRows.map Grid.ofRows
private theorem box27686_30_gram2622_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2622_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2622_right := by decide +kernel

private def box27686_30_gram2623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2622_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a363529671862176213270a940974086b996b861a598a396a38193978382735273a073a653635287a1537170518621a94061a5a67598a387a38193a98382735273a073765387a175a1a471a371a6219840))).map Grid.toRows)
private def box27686_30_gram2623_run0 : Option (Grid 12) := box27686_30_gram2623_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2623_run0_eq : (box27686_30_gram2622_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a363529671862176213270a940974086b996b861a598a396a38193978382735273a073a653635287a1537170518621a94061a5a67598a387a38193a98382735273a073765387a175a1a471a371a6219840)) = box27686_30_gram2623_run0 := by decide +kernel

private def box27686_30_gram2623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2623_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b698a363529671862176213270a940974086b9))).map Grid.toRows)
private def box27686_30_gram2623_run32 : Option (Grid 12) := box27686_30_gram2623_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2623_run32_eq : (box27686_30_gram2623_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b698a363529671862176213270a940974086b9)) = box27686_30_gram2623_run32 := by decide +kernel

private theorem box27686_30_gram2623_run : box27686_30_gram2622_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b698a363529671862176213270a940974086b996b861a598a396a38193978382735273a073a653635287a1537170518621a94061a5a67598a387a38193a98382735273a073765387a175a1a471a371a6219840) = box27686_30_gram2623_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b698a363529671862176213270a940974086b996b861a598a396a38193978382735273a073a653635287a1537170518621a94061a5a67598a387a38193a98382735273a073765387a175a1a471a371a6219840 box27686_30_gram2623_run0_eq (box27686_30_gram2623_run32_eq)

def box27686_30_gram2623 : Tree 12 := .close 45 0x63b996b8b39898b698a363529671862176213270a940974086b996b861a598a396a38193978382735273a073a653635287a1537170518621a94061a5a67598a387a38193a98382735273a073765387a175a1a471a371a6219840
private theorem box27686_30_gram2623_checked : box27686_30_gram2623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2622_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2623_run (by decide +kernel)

private def box27686_30_gram2624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2622_right.bind (run row27686Orientation.signs 32 0x8162826186b996b8617598a38193967186217621a9409740914086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67598a387a3a98382735273a073a653765387a175a1a471a371a0519840))).map Grid.toRows)
private def box27686_30_gram2624_run0 : Option (Grid 12) := box27686_30_gram2624_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2624_run0_eq : (box27686_30_gram2622_right.bind (run row27686Orientation.signs 32 0x8162826186b996b8617598a38193967186217621a9409740914086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67598a387a3a98382735273a073a653765387a175a1a471a371a0519840)) = box27686_30_gram2624_run0 := by decide +kernel

private def box27686_30_gram2624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2624_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b8617598a38193967186217621a9409740914086b9))).map Grid.toRows)
private def box27686_30_gram2624_run32 : Option (Grid 12) := box27686_30_gram2624_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2624_run32_eq : (box27686_30_gram2624_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b8617598a38193967186217621a9409740914086b9)) = box27686_30_gram2624_run32 := by decide +kernel

private theorem box27686_30_gram2624_run : box27686_30_gram2622_right.bind (run row27686Orientation.signs 46 0x8162826186b996b8617598a38193967186217621a9409740914086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67598a387a3a98382735273a073a653765387a175a1a471a371a0519840) = box27686_30_gram2624_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8162826186b996b8617598a38193967186217621a9409740914086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67598a387a3a98382735273a073a653765387a175a1a471a371a0519840 box27686_30_gram2624_run0_eq (box27686_30_gram2624_run32_eq)

def box27686_30_gram2624 : Tree 12 := .close 46 0x8162826186b996b8617598a38193967186217621a9409740914086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67598a387a3a98382735273a073a653765387a175a1a471a371a0519840
private theorem box27686_30_gram2624_checked : box27686_30_gram2624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2622_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2624_run (by decide +kernel)

def box27686_30_gram2622 : Tree 12 := .split 26 0x847161a58193a653635298409140a27352732173807384714031327084a787a38493914390436372a37163715371437170313270 1 10 (125308936066736) box27686_30_gram2623 box27686_30_gram2624
private theorem box27686_30_gram2622_checked : box27686_30_gram2622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2620_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2622_run box27686_30_gram2622_left_eq box27686_30_gram2622_right_eq box27686_30_gram2623_checked box27686_30_gram2624_checked

def box27686_30_gram2620 : Tree 12 := .split 25 0x70515031a94098408493a983a0738073537170514031984084a7a67587a380a3a0738073507375a1a471a371637143717031 3 7 (51137553204794) box27686_30_gram2621 box27686_30_gram2622
private theorem box27686_30_gram2620_checked : box27686_30_gram2620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2619_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2620_run box27686_30_gram2620_left_eq box27686_30_gram2620_right_eq box27686_30_gram2621_checked box27686_30_gram2622_checked

private def box27686_30_gram2625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2619_right.bind (run row27686Orientation.signs 8 0x63724031327087a375a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2625_run0 : Option (Grid 12) := box27686_30_gram2625_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2625_run0_eq : (box27686_30_gram2619_right.bind (run row27686Orientation.signs 8 0x63724031327087a375a1a471a3717031)) = box27686_30_gram2625_run0 := by decide +kernel

private theorem box27686_30_gram2625_run : box27686_30_gram2619_right.bind (run row27686Orientation.signs 8 0x63724031327087a375a1a471a3717031) = box27686_30_gram2625_run0 :=
  box27686_30_gram2625_run0_eq

private def box27686_30_gram2625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2625_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2625_left : Option (Grid 12) := box27686_30_gram2625_leftRows.map Grid.ofRows
private theorem box27686_30_gram2625_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2625_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2625_left := by decide +kernel

private def box27686_30_gram2625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2625_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2625_right : Option (Grid 12) := box27686_30_gram2625_rightRows.map Grid.ofRows
private theorem box27686_30_gram2625_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2625_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2625_right := by decide +kernel

private def box27686_30_gram2626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2625_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b861a59671a621862176219840617584938273817387a18471973176219840914084a761a5a273817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2626_run0 : Option (Grid 12) := box27686_30_gram2626_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2626_run0_eq : (box27686_30_gram2625_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b861a59671a621862176219840617584938273817387a18471973176219840914084a761a5a273817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270)) = box27686_30_gram2626_run0 := by decide +kernel

private def box27686_30_gram2626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2626_run0.bind (run row27686Orientation.signs 22 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b861a59671a621862176219840))).map Grid.toRows)
private def box27686_30_gram2626_run32 : Option (Grid 12) := box27686_30_gram2626_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2626_run32_eq : (box27686_30_gram2626_run0.bind (run row27686Orientation.signs 22 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b861a59671a621862176219840)) = box27686_30_gram2626_run32 := by decide +kernel

private theorem box27686_30_gram2626_run : box27686_30_gram2625_left.bind (run row27686Orientation.signs 54 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b861a59671a621862176219840617584938273817387a18471973176219840914084a761a5a273817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270) = box27686_30_gram2626_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b861a59671a621862176219840617584938273817387a18471973176219840914084a761a5a273817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270 box27686_30_gram2626_run0_eq (box27686_30_gram2626_run32_eq)

def box27686_30_gram2626 : Tree 12 := .close 54 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b861a59671a621862176219840617584938273817387a18471973176219840914084a761a5a273817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270
private theorem box27686_30_gram2626_checked : box27686_30_gram2626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2625_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2626_run (by decide +kernel)

private def box27686_30_gram2627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2625_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b8617581938273967186217621984061758471762161a587a19731a62184a761a58493a2738273817321738073a653765391439043635287a140313270984084a743a787a3527381738073a371537143717031))).map Grid.toRows)
private def box27686_30_gram2627_run0 : Option (Grid 12) := box27686_30_gram2627_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2627_run0_eq : (box27686_30_gram2625_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b8617581938273967186217621984061758471762161a587a19731a62184a761a58493a2738273817321738073a653765391439043635287a140313270984084a743a787a3527381738073a371537143717031)) = box27686_30_gram2627_run0 := by decide +kernel

private def box27686_30_gram2627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2627_run0.bind (run row27686Orientation.signs 17 0x86b996b898b696718621762186b996b8617581938273967186217621984061758471))).map Grid.toRows)
private def box27686_30_gram2627_run32 : Option (Grid 12) := box27686_30_gram2627_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2627_run32_eq : (box27686_30_gram2627_run0.bind (run row27686Orientation.signs 17 0x86b996b898b696718621762186b996b8617581938273967186217621984061758471)) = box27686_30_gram2627_run32 := by decide +kernel

private theorem box27686_30_gram2627_run : box27686_30_gram2625_right.bind (run row27686Orientation.signs 49 0x86b996b898b696718621762186b996b8617581938273967186217621984061758471762161a587a19731a62184a761a58493a2738273817321738073a653765391439043635287a140313270984084a743a787a3527381738073a371537143717031) = box27686_30_gram2627_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b696718621762186b996b8617581938273967186217621984061758471762161a587a19731a62184a761a58493a2738273817321738073a653765391439043635287a140313270984084a743a787a3527381738073a371537143717031 box27686_30_gram2627_run0_eq (box27686_30_gram2627_run32_eq)

def box27686_30_gram2627 : Tree 12 := .close 49 0x86b996b898b696718621762186b996b8617581938273967186217621984061758471762161a587a19731a62184a761a58493a2738273817321738073a653765391439043635287a140313270984084a743a787a3527381738073a371537143717031
private theorem box27686_30_gram2627_checked : box27686_30_gram2627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2625_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2627_run (by decide +kernel)

def box27686_30_gram2625 : Tree 12 := .split 8 0x63724031327087a375a1a471a3717031 3 7 (51137553204794) box27686_30_gram2626 box27686_30_gram2627
private theorem box27686_30_gram2625_checked : box27686_30_gram2625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2619_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2625_run box27686_30_gram2625_left_eq box27686_30_gram2625_right_eq box27686_30_gram2626_checked box27686_30_gram2627_checked

def box27686_30_gram2619 : Tree 12 := .split 4 0x43a787a1a471a371 1 7 (-62734214503372) box27686_30_gram2620 box27686_30_gram2625
theorem box27686_30_gram2619_checked : box27686_30_gram2619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2618_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2619_run box27686_30_gram2619_left_eq box27686_30_gram2619_right_eq box27686_30_gram2620_checked box27686_30_gram2625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
