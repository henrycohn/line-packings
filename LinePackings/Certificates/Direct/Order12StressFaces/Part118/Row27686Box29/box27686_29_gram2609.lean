module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2593_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_29_gram2609_run0 : Option (Grid 12) := box27686_29_gram2609_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2609_run0_eq : (box27686_29_gram2593_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_29_gram2609_run0 := by decide +kernel

private theorem box27686_29_gram2609_run : box27686_29_gram2593_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_29_gram2609_run0 :=
  box27686_29_gram2609_run0_eq

private def box27686_29_gram2609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2609_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2609_left : Option (Grid 12) := box27686_29_gram2609_leftRows.map Grid.ofRows
private theorem box27686_29_gram2609_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2609_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2609_left := by decide +kernel

private def box27686_29_gram2609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2609_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2609_right : Option (Grid 12) := box27686_29_gram2609_rightRows.map Grid.ofRows
private theorem box27686_29_gram2609_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2609_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2609_right := by decide +kernel

private def box27686_29_gram2610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2609_left.bind (run row27686Orientation.signs 11 0x5273637287a153714031327043a7a67575a1a4717031))).map Grid.toRows)
private def box27686_29_gram2610_run0 : Option (Grid 12) := box27686_29_gram2610_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2610_run0_eq : (box27686_29_gram2609_left.bind (run row27686Orientation.signs 11 0x5273637287a153714031327043a7a67575a1a4717031)) = box27686_29_gram2610_run0 := by decide +kernel

private theorem box27686_29_gram2610_run : box27686_29_gram2609_left.bind (run row27686Orientation.signs 11 0x5273637287a153714031327043a7a67575a1a4717031) = box27686_29_gram2610_run0 :=
  box27686_29_gram2610_run0_eq

private def box27686_29_gram2610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2610_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2610_left : Option (Grid 12) := box27686_29_gram2610_leftRows.map Grid.ofRows
private theorem box27686_29_gram2610_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2610_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2610_left := by decide +kernel

private def box27686_29_gram2610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2610_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2610_right : Option (Grid 12) := box27686_29_gram2610_rightRows.map Grid.ofRows
private theorem box27686_29_gram2610_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2610_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2610_right := by decide +kernel

private def box27686_29_gram2611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2610_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b898b661a59671a6218621762186b961a59873a27382738173217387a196719731a621762132a09740914061a597a3a27381732173a653914390436352403132a0a940984084a743a787a380a3a2735273a073807376536352a371537170313270))).map Grid.toRows)
private def box27686_29_gram2611_run0 : Option (Grid 12) := box27686_29_gram2611_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2611_run0_eq : (box27686_29_gram2610_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b898b661a59671a6218621762186b961a59873a27382738173217387a196719731a621762132a09740914061a597a3a27381732173a653914390436352403132a0a940984084a743a787a380a3a2735273a073807376536352a371537170313270)) = box27686_29_gram2611_run0 := by decide +kernel

private def box27686_29_gram2611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2611_run0.bind (run row27686Orientation.signs 23 0x96b898b696718621762186b996b898b661a59671a6218621762186b961a59873a27382738173217387a196719731))).map Grid.toRows)
private def box27686_29_gram2611_run32 : Option (Grid 12) := box27686_29_gram2611_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2611_run32_eq : (box27686_29_gram2611_run0.bind (run row27686Orientation.signs 23 0x96b898b696718621762186b996b898b661a59671a6218621762186b961a59873a27382738173217387a196719731)) = box27686_29_gram2611_run32 := by decide +kernel

private theorem box27686_29_gram2611_run : box27686_29_gram2610_left.bind (run row27686Orientation.signs 55 0x96b898b696718621762186b996b898b661a59671a6218621762186b961a59873a27382738173217387a196719731a621762132a09740914061a597a3a27381732173a653914390436352403132a0a940984084a743a787a380a3a2735273a073807376536352a371537170313270) = box27686_29_gram2611_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x96b898b696718621762186b996b898b661a59671a6218621762186b961a59873a27382738173217387a196719731a621762132a09740914061a597a3a27381732173a653914390436352403132a0a940984084a743a787a380a3a2735273a073807376536352a371537170313270 box27686_29_gram2611_run0_eq (box27686_29_gram2611_run32_eq)

def box27686_29_gram2611 : Tree 12 := .close 55 0x96b898b696718621762186b996b898b661a59671a6218621762186b961a59873a27382738173217387a196719731a621762132a09740914061a597a3a27381732173a653914390436352403132a0a940984084a743a787a380a3a2735273a073807376536352a371537170313270
private theorem box27686_29_gram2611_checked : box27686_29_gram2611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2610_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2611_run (by decide +kernel)

private def box27686_29_gram2612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2610_right.bind (run row27686Orientation.signs 32 0x976196b898b661a586b996b898b69671a6218621762186b961a59671a62161a597a39873a6217621a9409840974084a721a761a597a3a2738273817321738073914390434031a6213270a94043a761a587a3a2732173a073a65376536352a371537170313270))).map Grid.toRows)
private def box27686_29_gram2612_run0 : Option (Grid 12) := box27686_29_gram2612_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2612_run0_eq : (box27686_29_gram2610_right.bind (run row27686Orientation.signs 32 0x976196b898b661a586b996b898b69671a6218621762186b961a59671a62161a597a39873a6217621a9409840974084a721a761a597a3a2738273817321738073914390434031a6213270a94043a761a587a3a2732173a073a65376536352a371537170313270)) = box27686_29_gram2612_run0 := by decide +kernel

private def box27686_29_gram2612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2612_run0.bind (run row27686Orientation.signs 19 0x976196b898b661a586b996b898b69671a6218621762186b961a59671a62161a597a39873a621))).map Grid.toRows)
private def box27686_29_gram2612_run32 : Option (Grid 12) := box27686_29_gram2612_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2612_run32_eq : (box27686_29_gram2612_run0.bind (run row27686Orientation.signs 19 0x976196b898b661a586b996b898b69671a6218621762186b961a59671a62161a597a39873a621)) = box27686_29_gram2612_run32 := by decide +kernel

private theorem box27686_29_gram2612_run : box27686_29_gram2610_right.bind (run row27686Orientation.signs 51 0x976196b898b661a586b996b898b69671a6218621762186b961a59671a62161a597a39873a6217621a9409840974084a721a761a597a3a2738273817321738073914390434031a6213270a94043a761a587a3a2732173a073a65376536352a371537170313270) = box27686_29_gram2612_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x976196b898b661a586b996b898b69671a6218621762186b961a59671a62161a597a39873a6217621a9409840974084a721a761a597a3a2738273817321738073914390434031a6213270a94043a761a587a3a2732173a073a65376536352a371537170313270 box27686_29_gram2612_run0_eq (box27686_29_gram2612_run32_eq)

def box27686_29_gram2612 : Tree 12 := .close 51 0x976196b898b661a586b996b898b69671a6218621762186b961a59671a62161a597a39873a6217621a9409840974084a721a761a597a3a2738273817321738073914390434031a6213270a94043a761a587a3a2732173a073a65376536352a371537170313270
private theorem box27686_29_gram2612_checked : box27686_29_gram2612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2610_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2612_run (by decide +kernel)

def box27686_29_gram2610 : Tree 12 := .split 11 0x5273637287a153714031327043a7a67575a1a4717031 3 7 (50748420181868) box27686_29_gram2611 box27686_29_gram2612
private theorem box27686_29_gram2610_checked : box27686_29_gram2610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2609_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2610_run box27686_29_gram2610_left_eq box27686_29_gram2610_right_eq box27686_29_gram2611_checked box27686_29_gram2612_checked

private def box27686_29_gram2613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2609_right.bind (run row27686Orientation.signs 32 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a597a390a3a27382732173b7819671a621762132a0a9409840914061a597a390a3b193a2732173a62132a0a9406175b384a273762132a021a761a5b79490a3a27321738073a653765363528471973132a0a940914084a781a780a3a27352739143637287a15371a0314031327043a781a787a3a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2613_run0 : Option (Grid 12) := box27686_29_gram2613_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2613_run0_eq : (box27686_29_gram2609_right.bind (run row27686Orientation.signs 32 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a597a390a3a27382732173b7819671a621762132a0a9409840914061a597a390a3b193a2732173a62132a0a9406175b384a273762132a021a761a5b79490a3a27321738073a653765363528471973132a0a940914084a781a780a3a27352739143637287a15371a0314031327043a781a787a3a07287a175a1a471a37143717031)) = box27686_29_gram2613_run0 := by decide +kernel

private def box27686_29_gram2613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2613_run0.bind (run row27686Orientation.signs 32 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a597a390a3a27382732173b7819671a621762132a0a9409840914061a597a390a3b193a2732173a62132a0a9406175b384a273762132a021a761a5b79490a3a273))).map Grid.toRows)
private def box27686_29_gram2613_run32 : Option (Grid 12) := box27686_29_gram2613_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2613_run32_eq : (box27686_29_gram2613_run0.bind (run row27686Orientation.signs 32 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a597a390a3a27382732173b7819671a621762132a0a9409840914061a597a390a3b193a2732173a62132a0a9406175b384a273762132a021a761a5b79490a3a273)) = box27686_29_gram2613_run32 := by decide +kernel

private def box27686_29_gram2613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2613_run32.bind (run row27686Orientation.signs 17 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a5))).map Grid.toRows)
private def box27686_29_gram2613_run64 : Option (Grid 12) := box27686_29_gram2613_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2613_run64_eq : (box27686_29_gram2613_run32.bind (run row27686Orientation.signs 17 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a5)) = box27686_29_gram2613_run64 := by decide +kernel

private theorem box27686_29_gram2613_run : box27686_29_gram2609_right.bind (run row27686Orientation.signs 81 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a597a390a3a27382732173b7819671a621762132a0a9409840914061a597a390a3b193a2732173a62132a0a9406175b384a273762132a021a761a5b79490a3a27321738073a653765363528471973132a0a940914084a781a780a3a27352739143637287a15371a0314031327043a781a787a3a07287a175a1a471a37143717031) = box27686_29_gram2613_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a597a390a3a27382732173b7819671a621762132a0a9409840914061a597a390a3b193a2732173a62132a0a9406175b384a273762132a021a761a5b79490a3a27321738073a653765363528471973132a0a940914084a781a780a3a27352739143637287a15371a0314031327043a781a787a3a07287a175a1a471a37143717031 box27686_29_gram2613_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a597a390a3a27382732173b7819671a621762132a0a9409840914061a597a390a3b193a2732173a62132a0a9406175b384a273762132a021a761a5b79490a3a273 box27686_29_gram2613_run32_eq (box27686_29_gram2613_run64_eq))

private def box27686_29_gram2613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2613_run64 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2613_left : Option (Grid 12) := box27686_29_gram2613_leftRows.map Grid.ofRows
private theorem box27686_29_gram2613_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2613_run64 0 0 3 7 (50748420181868) false = box27686_29_gram2613_left := by decide +kernel

private def box27686_29_gram2613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2613_run64 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2613_right : Option (Grid 12) := box27686_29_gram2613_rightRows.map Grid.ofRows
private theorem box27686_29_gram2613_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2613_run64 0 0 3 7 (50748420181868) true = box27686_29_gram2613_right := by decide +kernel

private def box27686_29_gram2614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2613_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b765b573b173b781b761a62186217621b175b18475a3b193a273827321739143b781847132a043a781a7b384b18487a3b193b573a2739143a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2614_run0 : Option (Grid 12) := box27686_29_gram2614_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2614_run0_eq : (box27686_29_gram2613_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b765b573b173b781b761a62186217621b175b18475a3b193a273827321739143b781847132a043a781a7b384b18487a3b193b573a2739143a072a371537143717031)) = box27686_29_gram2614_run0 := by decide +kernel

private def box27686_29_gram2614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2614_run0.bind (run row27686Orientation.signs 4 0x81b6b17661a5b765))).map Grid.toRows)
private def box27686_29_gram2614_run32 : Option (Grid 12) := box27686_29_gram2614_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2614_run32_eq : (box27686_29_gram2614_run0.bind (run row27686Orientation.signs 4 0x81b6b17661a5b765)) = box27686_29_gram2614_run32 := by decide +kernel

private theorem box27686_29_gram2614_run : box27686_29_gram2613_left.bind (run row27686Orientation.signs 36 0x81b6b17661a5b765b573b173b781b761a62186217621b175b18475a3b193a273827321739143b781847132a043a781a7b384b18487a3b193b573a2739143a072a371537143717031) = box27686_29_gram2614_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81b6b17661a5b765b573b173b781b761a62186217621b175b18475a3b193a273827321739143b781847132a043a781a7b384b18487a3b193b573a2739143a072a371537143717031 box27686_29_gram2614_run0_eq (box27686_29_gram2614_run32_eq)

def box27686_29_gram2614 : Tree 12 := .close 36 0x81b6b17661a5b765b573b173b781b761a62186217621b175b18475a3b193a273827321739143b781847132a043a781a7b384b18487a3b193b573a2739143a072a371537143717031
private theorem box27686_29_gram2614_checked : box27686_29_gram2614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2613_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2614_run (by decide +kernel)

private def box27686_29_gram2615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2613_right.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a296719731a62186217621984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a721a798b697a387a390a3a27382738173217380739143a0729671a371437197317031))).map Grid.toRows)
private def box27686_29_gram2615_run0 : Option (Grid 12) := box27686_29_gram2615_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2615_run0_eq : (box27686_29_gram2613_right.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a296719731a62186217621984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a721a798b697a387a390a3a27382738173217380739143a0729671a371437197317031)) = box27686_29_gram2615_run0 := by decide +kernel

private def box27686_29_gram2615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2615_run0.bind (run row27686Orientation.signs 25 0x61b8b19898b661a581a296719731a62186217621984086b996b821a798b661a597a390a380a3a273827381732173914387a1))).map Grid.toRows)
private def box27686_29_gram2615_run32 : Option (Grid 12) := box27686_29_gram2615_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2615_run32_eq : (box27686_29_gram2615_run0.bind (run row27686Orientation.signs 25 0x61b8b19898b661a581a296719731a62186217621984086b996b821a798b661a597a390a380a3a273827381732173914387a1)) = box27686_29_gram2615_run32 := by decide +kernel

private theorem box27686_29_gram2615_run : box27686_29_gram2613_right.bind (run row27686Orientation.signs 57 0x61b8b19898b661a581a296719731a62186217621984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a721a798b697a387a390a3a27382738173217380739143a0729671a371437197317031) = box27686_29_gram2615_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x61b8b19898b661a581a296719731a62186217621984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a721a798b697a387a390a3a27382738173217380739143a0729671a371437197317031 box27686_29_gram2615_run0_eq (box27686_29_gram2615_run32_eq)

def box27686_29_gram2615 : Tree 12 := .close 57 0x61b8b19898b661a581a296719731a62186217621984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a721a798b697a387a390a3a27382738173217380739143a0729671a371437197317031
private theorem box27686_29_gram2615_checked : box27686_29_gram2615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2613_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2615_run (by decide +kernel)

def box27686_29_gram2613 : Tree 12 := .split 81 0x86b998b686b998b69671862186b998b661a59671a62186217621984086b921a761a597a390a3a27382732173b7819671a621762132a0a9409840914061a597a390a3b193a2732173a62132a0a9406175b384a273762132a021a761a5b79490a3a27321738073a653765363528471973132a0a940914084a781a780a3a27352739143637287a15371a0314031327043a781a787a3a07287a175a1a471a37143717031 3 7 (50748420181868) box27686_29_gram2614 box27686_29_gram2615
private theorem box27686_29_gram2613_checked : box27686_29_gram2613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2609_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2613_run box27686_29_gram2613_left_eq box27686_29_gram2613_right_eq box27686_29_gram2614_checked box27686_29_gram2615_checked

def box27686_29_gram2609 : Tree 12 := .split 2 0x43a7a371 1 7 (-62419363790849) box27686_29_gram2610 box27686_29_gram2613
theorem box27686_29_gram2609_checked : box27686_29_gram2609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2593_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2609_run box27686_29_gram2609_left_eq box27686_29_gram2609_right_eq box27686_29_gram2610_checked box27686_29_gram2613_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
