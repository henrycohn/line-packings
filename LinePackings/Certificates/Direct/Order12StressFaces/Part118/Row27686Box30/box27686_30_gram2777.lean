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
private def box27686_30_gram2777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2759_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_30_gram2777_run0 : Option (Grid 12) := box27686_30_gram2777_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2777_run0_eq : (box27686_30_gram2759_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_30_gram2777_run0 := by decide +kernel

private theorem box27686_30_gram2777_run : box27686_30_gram2759_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_30_gram2777_run0 :=
  box27686_30_gram2777_run0_eq

private def box27686_30_gram2777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2777_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2777_left : Option (Grid 12) := box27686_30_gram2777_leftRows.map Grid.ofRows
private theorem box27686_30_gram2777_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2777_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2777_left := by decide +kernel

private def box27686_30_gram2777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2777_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2777_right : Option (Grid 12) := box27686_30_gram2777_rightRows.map Grid.ofRows
private theorem box27686_30_gram2777_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2777_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2777_right := by decide +kernel

private def box27686_30_gram2778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2777_left.bind (run row27686Orientation.signs 12 0x637287a14031327043a7a6755073914375a1a47143717031))).map Grid.toRows)
private def box27686_30_gram2778_run0 : Option (Grid 12) := box27686_30_gram2778_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2778_run0_eq : (box27686_30_gram2777_left.bind (run row27686Orientation.signs 12 0x637287a14031327043a7a6755073914375a1a47143717031)) = box27686_30_gram2778_run0 := by decide +kernel

private theorem box27686_30_gram2778_run : box27686_30_gram2777_left.bind (run row27686Orientation.signs 12 0x637287a14031327043a7a6755073914375a1a47143717031) = box27686_30_gram2778_run0 :=
  box27686_30_gram2778_run0_eq

private def box27686_30_gram2778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2778_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2778_left : Option (Grid 12) := box27686_30_gram2778_leftRows.map Grid.ofRows
private theorem box27686_30_gram2778_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2778_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2778_left := by decide +kernel

private def box27686_30_gram2778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2778_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2778_right : Option (Grid 12) := box27686_30_gram2778_rightRows.map Grid.ofRows
private theorem box27686_30_gram2778_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2778_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2778_right := by decide +kernel

private def box27686_30_gram2779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2778_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59671a621862186b998b661a5a273827321739671a6218621762132a086b961a597a39873a2738273817321739671a621762132a0a9409740914061a5a2732173a653914390437692635287a1a0515031403192a032a0a9409840974084a743a787a381a380a3a2735273a0739043a37153714371973170313270))).map Grid.toRows)
private def box27686_30_gram2779_run0 : Option (Grid 12) := box27686_30_gram2779_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2779_run0_eq : (box27686_30_gram2778_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59671a621862186b998b661a5a273827321739671a6218621762132a086b961a597a39873a2738273817321739671a621762132a0a9409740914061a5a2732173a653914390437692635287a1a0515031403192a032a0a9409840974084a743a787a381a380a3a2735273a0739043a37153714371973170313270)) = box27686_30_gram2779_run0 := by decide +kernel

private def box27686_30_gram2779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2779_run0.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59671a621862186b998b661a5a273827321739671a6218621762132a086b961a597a39873a2738273817321739671a621762132a0a94097409140))).map Grid.toRows)
private def box27686_30_gram2779_run32 : Option (Grid 12) := box27686_30_gram2779_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2779_run32_eq : (box27686_30_gram2779_run0.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59671a621862186b998b661a5a273827321739671a6218621762132a086b961a597a39873a2738273817321739671a621762132a0a94097409140)) = box27686_30_gram2779_run32 := by decide +kernel

private def box27686_30_gram2779_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2779_run32.bind (run row27686Orientation.signs 2 0x97617621))).map Grid.toRows)
private def box27686_30_gram2779_run64 : Option (Grid 12) := box27686_30_gram2779_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2779_run64_eq : (box27686_30_gram2779_run32.bind (run row27686Orientation.signs 2 0x97617621)) = box27686_30_gram2779_run64 := by decide +kernel

private theorem box27686_30_gram2779_run : box27686_30_gram2778_left.bind (run row27686Orientation.signs 66 0x9761762196b898b661a59671a621862186b998b661a5a273827321739671a6218621762132a086b961a597a39873a2738273817321739671a621762132a0a9409740914061a5a2732173a653914390437692635287a1a0515031403192a032a0a9409840974084a743a787a381a380a3a2735273a0739043a37153714371973170313270) = box27686_30_gram2779_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x9761762196b898b661a59671a621862186b998b661a5a273827321739671a6218621762132a086b961a597a39873a2738273817321739671a621762132a0a9409740914061a5a2732173a653914390437692635287a1a0515031403192a032a0a9409840974084a743a787a381a380a3a2735273a0739043a37153714371973170313270 box27686_30_gram2779_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x9761762196b898b661a59671a621862186b998b661a5a273827321739671a6218621762132a086b961a597a39873a2738273817321739671a621762132a0a94097409140 box27686_30_gram2779_run32_eq (box27686_30_gram2779_run64_eq))

def box27686_30_gram2779 : Tree 12 := .close 66 0x9761762196b898b661a59671a621862186b998b661a5a273827321739671a6218621762132a086b961a597a39873a2738273817321739671a621762132a0a9409740914061a5a2732173a653914390437692635287a1a0515031403192a032a0a9409840974084a743a787a381a380a3a2735273a0739043a37153714371973170313270
private theorem box27686_30_gram2779_checked : box27686_30_gram2779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2778_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2779_run (by decide +kernel)

private def box27686_30_gram2780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2778_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a59671a621762121a761a597a39873a2738273a62132a0a9409840974084a721a761a597a3a27321738073a653914390436352a0515031403132a03270a94043a787a381a35273a0737653a072a371537170313270))).map Grid.toRows)
private def box27686_30_gram2780_run0 : Option (Grid 12) := box27686_30_gram2780_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2780_run0_eq : (box27686_30_gram2778_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a59671a621762121a761a597a39873a2738273a62132a0a9409840974084a721a761a597a3a27321738073a653914390436352a0515031403132a03270a94043a787a381a35273a0737653a072a371537170313270)) = box27686_30_gram2780_run0 := by decide +kernel

private def box27686_30_gram2780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2780_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a59671a621762121a761a597a39873a2738273a621))).map Grid.toRows)
private def box27686_30_gram2780_run32 : Option (Grid 12) := box27686_30_gram2780_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2780_run32_eq : (box27686_30_gram2780_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a59671a621762121a761a597a39873a2738273a621)) = box27686_30_gram2780_run32 := by decide +kernel

private theorem box27686_30_gram2780_run : box27686_30_gram2778_right.bind (run row27686Orientation.signs 64 0x96b898b69671862186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a59671a621762121a761a597a39873a2738273a62132a0a9409840974084a721a761a597a3a27321738073a653914390436352a0515031403132a03270a94043a787a381a35273a0737653a072a371537170313270) = box27686_30_gram2780_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x96b898b69671862186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a59671a621762121a761a597a39873a2738273a62132a0a9409840974084a721a761a597a3a27321738073a653914390436352a0515031403132a03270a94043a787a381a35273a0737653a072a371537170313270 box27686_30_gram2780_run0_eq (box27686_30_gram2780_run32_eq)

def box27686_30_gram2780 : Tree 12 := .close 64 0x96b898b69671862186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a59671a621762121a761a597a39873a2738273a62132a0a9409840974084a721a761a597a3a27321738073a653914390436352a0515031403132a03270a94043a787a381a35273a0737653a072a371537170313270
private theorem box27686_30_gram2780_checked : box27686_30_gram2780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2778_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2780_run (by decide +kernel)

def box27686_30_gram2778 : Tree 12 := .split 12 0x637287a14031327043a7a6755073914375a1a47143717031 3 7 (51137553204794) box27686_30_gram2779 box27686_30_gram2780
private theorem box27686_30_gram2778_checked : box27686_30_gram2778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2777_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2778_run box27686_30_gram2778_left_eq box27686_30_gram2778_right_eq box27686_30_gram2779_checked box27686_30_gram2780_checked

private def box27686_30_gram2781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2777_right.bind (run row27686Orientation.signs 32 0x61a5a621762132a0a940984061a597a390a3a2732173a62132a0914021a761a5a2738471a62132a0a94081a761a5b794b384b18497a390a3a27321738073a6537653635232a0a94080a3a27352739143637287a15371a0314031327084a743a781a787a3a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram2781_run0 : Option (Grid 12) := box27686_30_gram2781_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2781_run0_eq : (box27686_30_gram2777_right.bind (run row27686Orientation.signs 32 0x61a5a621762132a0a940984061a597a390a3a2732173a62132a0914021a761a5a2738471a62132a0a94081a761a5b794b384b18497a390a3a27321738073a6537653635232a0a94080a3a27352739143637287a15371a0314031327084a743a781a787a3a07287a175a1a471a37143717031)) = box27686_30_gram2781_run0 := by decide +kernel

private def box27686_30_gram2781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2781_run0.bind (run row27686Orientation.signs 25 0x61a5a621762132a0a940984061a597a390a3a2732173a62132a0914021a761a5a2738471a62132a0a94081a761a5b794b384))).map Grid.toRows)
private def box27686_30_gram2781_run32 : Option (Grid 12) := box27686_30_gram2781_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2781_run32_eq : (box27686_30_gram2781_run0.bind (run row27686Orientation.signs 25 0x61a5a621762132a0a940984061a597a390a3a2732173a62132a0914021a761a5a2738471a62132a0a94081a761a5b794b384)) = box27686_30_gram2781_run32 := by decide +kernel

private theorem box27686_30_gram2781_run : box27686_30_gram2777_right.bind (run row27686Orientation.signs 57 0x61a5a621762132a0a940984061a597a390a3a2732173a62132a0914021a761a5a2738471a62132a0a94081a761a5b794b384b18497a390a3a27321738073a6537653635232a0a94080a3a27352739143637287a15371a0314031327084a743a781a787a3a07287a175a1a471a37143717031) = box27686_30_gram2781_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x61a5a621762132a0a940984061a597a390a3a2732173a62132a0914021a761a5a2738471a62132a0a94081a761a5b794b384b18497a390a3a27321738073a6537653635232a0a94080a3a27352739143637287a15371a0314031327084a743a781a787a3a07287a175a1a471a37143717031 box27686_30_gram2781_run0_eq (box27686_30_gram2781_run32_eq)

private def box27686_30_gram2781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2781_run32 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2781_left : Option (Grid 12) := box27686_30_gram2781_leftRows.map Grid.ofRows
private theorem box27686_30_gram2781_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2781_run32 0 0 3 7 (51137553204794) false = box27686_30_gram2781_left := by decide +kernel

private def box27686_30_gram2781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2781_run32 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2781_right : Option (Grid 12) := box27686_30_gram2781_rightRows.map Grid.ofRows
private theorem box27686_30_gram2781_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2781_run32 0 0 3 7 (51137553204794) true = box27686_30_gram2781_right := by decide +kernel

private def box27686_30_gram2782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2781_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b173b781b761a6218621762186b961a5b375b175b193a273827321739143b7819671b5719731a62132a043a781a787a375a3b193a2739143a072b781a37143717031))).map Grid.toRows)
private def box27686_30_gram2782_run0 : Option (Grid 12) := box27686_30_gram2782_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2782_run0_eq : (box27686_30_gram2781_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b173b781b761a6218621762186b961a5b375b175b193a273827321739143b7819671b5719731a62132a043a781a787a375a3b193a2739143a072b781a37143717031)) = box27686_30_gram2782_run0 := by decide +kernel

private def box27686_30_gram2782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2782_run0.bind (run row27686Orientation.signs 4 0x81b6b17661a5b173))).map Grid.toRows)
private def box27686_30_gram2782_run32 : Option (Grid 12) := box27686_30_gram2782_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2782_run32_eq : (box27686_30_gram2782_run0.bind (run row27686Orientation.signs 4 0x81b6b17661a5b173)) = box27686_30_gram2782_run32 := by decide +kernel

private theorem box27686_30_gram2782_run : box27686_30_gram2781_left.bind (run row27686Orientation.signs 36 0x81b6b17661a5b173b781b761a6218621762186b961a5b375b175b193a273827321739143b7819671b5719731a62132a043a781a787a375a3b193a2739143a072b781a37143717031) = box27686_30_gram2782_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81b6b17661a5b173b781b761a6218621762186b961a5b375b175b193a273827321739143b7819671b5719731a62132a043a781a787a375a3b193a2739143a072b781a37143717031 box27686_30_gram2782_run0_eq (box27686_30_gram2782_run32_eq)

def box27686_30_gram2782 : Tree 12 := .close 36 0x81b6b17661a5b173b781b761a6218621762186b961a5b375b175b193a273827321739143b7819671b5719731a62132a043a781a787a375a3b193a2739143a072b781a37143717031
private theorem box27686_30_gram2782_checked : box27686_30_gram2782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2781_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2782_run (by decide +kernel)

private def box27686_30_gram2783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2781_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632132a0984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a781a721a797a387a390a380a3a2738273217380739143a0729671a371437197317031))).map Grid.toRows)
private def box27686_30_gram2783_run0 : Option (Grid 12) := box27686_30_gram2783_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2783_run0_eq : (box27686_30_gram2781_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632132a0984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a781a721a797a387a390a380a3a2738273217380739143a0729671a371437197317031)) = box27686_30_gram2783_run0 := by decide +kernel

private def box27686_30_gram2783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2783_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69671973186217621632132a0984086b996b821a798b661a597a390a380a3a273827381732173914387a1))).map Grid.toRows)
private def box27686_30_gram2783_run32 : Option (Grid 12) := box27686_30_gram2783_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2783_run32_eq : (box27686_30_gram2783_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69671973186217621632132a0984086b996b821a798b661a597a390a380a3a273827381732173914387a1)) = box27686_30_gram2783_run32 := by decide +kernel

private theorem box27686_30_gram2783_run : box27686_30_gram2781_right.bind (run row27686Orientation.signs 57 0x63b996b8b39898b69671973186217621632132a0984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a781a721a797a387a390a380a3a2738273217380739143a0729671a371437197317031) = box27686_30_gram2783_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b69671973186217621632132a0984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a781a721a797a387a390a380a3a2738273217380739143a0729671a371437197317031 box27686_30_gram2783_run0_eq (box27686_30_gram2783_run32_eq)

def box27686_30_gram2783 : Tree 12 := .close 57 0x63b996b8b39898b69671973186217621632132a0984086b996b821a798b661a597a390a380a3a273827381732173914387a180a1967184719731a0314031a6218621762132a0a9409840914086b943a781a721a797a387a390a380a3a2738273217380739143a0729671a371437197317031
private theorem box27686_30_gram2783_checked : box27686_30_gram2783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2781_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2783_run (by decide +kernel)

def box27686_30_gram2781 : Tree 12 := .split 57 0x61a5a621762132a0a940984061a597a390a3a2732173a62132a0914021a761a5a2738471a62132a0a94081a761a5b794b384b18497a390a3a27321738073a6537653635232a0a94080a3a27352739143637287a15371a0314031327084a743a781a787a3a07287a175a1a471a37143717031 3 7 (51137553204794) box27686_30_gram2782 box27686_30_gram2783
private theorem box27686_30_gram2781_checked : box27686_30_gram2781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2777_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2781_run box27686_30_gram2781_left_eq box27686_30_gram2781_right_eq box27686_30_gram2782_checked box27686_30_gram2783_checked

def box27686_30_gram2777 : Tree 12 := .split 2 0x43a7a371 1 7 (-62734214503372) box27686_30_gram2778 box27686_30_gram2781
theorem box27686_30_gram2777_checked : box27686_30_gram2777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2759_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2777_run box27686_30_gram2777_left_eq box27686_30_gram2777_right_eq box27686_30_gram2778_checked box27686_30_gram2781_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
