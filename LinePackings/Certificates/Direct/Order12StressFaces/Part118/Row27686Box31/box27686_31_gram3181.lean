module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram3181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3165_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371))).map Grid.toRows)
private def box27686_31_gram3181_run0 : Option (Grid 12) := box27686_31_gram3181_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3181_run0_eq : (box27686_31_gram3165_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371)) = box27686_31_gram3181_run0 := by decide +kernel

private theorem box27686_31_gram3181_run : box27686_31_gram3165_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371) = box27686_31_gram3181_run0 :=
  box27686_31_gram3181_run0_eq

private def box27686_31_gram3181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3181_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3181_left : Option (Grid 12) := box27686_31_gram3181_leftRows.map Grid.ofRows
private theorem box27686_31_gram3181_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3181_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3181_left := by decide +kernel

private def box27686_31_gram3181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3181_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3181_right : Option (Grid 12) := box27686_31_gram3181_rightRows.map Grid.ofRows
private theorem box27686_31_gram3181_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3181_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3181_right := by decide +kernel

private def box27686_31_gram3182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3181_left.bind (run row27686Orientation.signs 6 0x50736372327075a154717031))).map Grid.toRows)
private def box27686_31_gram3182_run0 : Option (Grid 12) := box27686_31_gram3182_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3182_run0_eq : (box27686_31_gram3181_left.bind (run row27686Orientation.signs 6 0x50736372327075a154717031)) = box27686_31_gram3182_run0 := by decide +kernel

private theorem box27686_31_gram3182_run : box27686_31_gram3181_left.bind (run row27686Orientation.signs 6 0x50736372327075a154717031) = box27686_31_gram3182_run0 :=
  box27686_31_gram3182_run0_eq

private def box27686_31_gram3182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3182_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3182_left : Option (Grid 12) := box27686_31_gram3182_leftRows.map Grid.ofRows
private theorem box27686_31_gram3182_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3182_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3182_left := by decide +kernel

private def box27686_31_gram3182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3182_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3182_right : Option (Grid 12) := box27686_31_gram3182_rightRows.map Grid.ofRows
private theorem box27686_31_gram3182_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3182_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3182_right := by decide +kernel

private def box27686_31_gram3183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3182_left.bind (run row27686Orientation.signs 21 0x2173762132a061a5a2732173a653765363527051503132a0a2735273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3183_run0 : Option (Grid 12) := box27686_31_gram3183_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3183_run0_eq : (box27686_31_gram3182_left.bind (run row27686Orientation.signs 21 0x2173762132a061a5a2732173a653765363527051503132a0a2735273a0739143a072a371537143717031)) = box27686_31_gram3183_run0 := by decide +kernel

private theorem box27686_31_gram3183_run : box27686_31_gram3182_left.bind (run row27686Orientation.signs 21 0x2173762132a061a5a2732173a653765363527051503132a0a2735273a0739143a072a371537143717031) = box27686_31_gram3183_run0 :=
  box27686_31_gram3183_run0_eq

private def box27686_31_gram3183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3183_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3183_left : Option (Grid 12) := box27686_31_gram3183_leftRows.map Grid.ofRows
private theorem box27686_31_gram3183_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3183_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3183_left := by decide +kernel

private def box27686_31_gram3183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3183_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3183_right : Option (Grid 12) := box27686_31_gram3183_rightRows.map Grid.ofRows
private theorem box27686_31_gram3183_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3183_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3183_right := by decide +kernel

private def box27686_31_gram3184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3183_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175827396718621762198a032a0a94086b996b898b661758273817321738073975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram3184_run0 : Option (Grid 12) := box27686_31_gram3184_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3184_run0_eq : (box27686_31_gram3183_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175827396718621762198a032a0a94086b996b898b661758273817321738073975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371)) = box27686_31_gram3184_run0 := by decide +kernel

private def box27686_31_gram3184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3184_run0.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b66175827396718621762198a032a0a94086b996b898b661758273817321738073975387a19671a05170519541973150318621))).map Grid.toRows)
private def box27686_31_gram3184_run32 : Option (Grid 12) := box27686_31_gram3184_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3184_run32_eq : (box27686_31_gram3184_run0.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b66175827396718621762198a032a0a94086b996b898b661758273817321738073975387a19671a05170519541973150318621)) = box27686_31_gram3184_run32 := by decide +kernel

private theorem box27686_31_gram3184_run : box27686_31_gram3183_left.bind (run row27686Orientation.signs 63 0x81628132826186b996b898b66175827396718621762198a032a0a94086b996b898b661758273817321738073975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371) = box27686_31_gram3184_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x81628132826186b996b898b66175827396718621762198a032a0a94086b996b898b661758273817321738073975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371 box27686_31_gram3184_run0_eq (box27686_31_gram3184_run32_eq)

def box27686_31_gram3184 : Tree 12 := .close 63 0x81628132826186b996b898b66175827396718621762198a032a0a94086b996b898b661758273817321738073975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371
private theorem box27686_31_gram3184_checked : box27686_31_gram3184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3183_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3184_run (by decide +kernel)

private def box27686_31_gram3185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3183_right.bind (run row27686Orientation.signs 7 0x61758273217332a032a787a3a371))).map Grid.toRows)
private def box27686_31_gram3185_run0 : Option (Grid 12) := box27686_31_gram3185_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3185_run0_eq : (box27686_31_gram3183_right.bind (run row27686Orientation.signs 7 0x61758273217332a032a787a3a371)) = box27686_31_gram3185_run0 := by decide +kernel

private theorem box27686_31_gram3185_run : box27686_31_gram3183_right.bind (run row27686Orientation.signs 7 0x61758273217332a032a787a3a371) = box27686_31_gram3185_run0 :=
  box27686_31_gram3185_run0_eq

private def box27686_31_gram3185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3185_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram3185_left : Option (Grid 12) := box27686_31_gram3185_leftRows.map Grid.ofRows
private theorem box27686_31_gram3185_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3185_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram3185_left := by decide +kernel

private def box27686_31_gram3185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3185_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram3185_right : Option (Grid 12) := box27686_31_gram3185_rightRows.map Grid.ofRows
private theorem box27686_31_gram3185_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3185_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram3185_right := by decide +kernel

private def box27686_31_gram3186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3185_left.bind (run row27686Orientation.signs 24 0x96b898b69843967184719731862198a0a94084a781a7617587a382a380a3a0739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram3186_run0 : Option (Grid 12) := box27686_31_gram3186_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3186_run0_eq : (box27686_31_gram3185_left.bind (run row27686Orientation.signs 24 0x96b898b69843967184719731862198a0a94084a781a7617587a382a380a3a0739143a07275a1a471a371437170317621)) = box27686_31_gram3186_run0 := by decide +kernel

private theorem box27686_31_gram3186_run : box27686_31_gram3185_left.bind (run row27686Orientation.signs 24 0x96b898b69843967184719731862198a0a94084a781a7617587a382a380a3a0739143a07275a1a471a371437170317621) = box27686_31_gram3186_run0 :=
  box27686_31_gram3186_run0_eq

def box27686_31_gram3186 : Tree 12 := .close 24 0x96b898b69843967184719731862198a0a94084a781a7617587a382a380a3a0739143a07275a1a471a371437170317621
private theorem box27686_31_gram3186_checked : box27686_31_gram3186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3185_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3186_run (by decide +kernel)

private def box27686_31_gram3187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3185_right.bind (run row27686Orientation.signs 32 0x96b898b6867587a385a38573a3729671857153719731762198a032a0a9402130321032a721a7617580a3a273a07380739143a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram3187_run0 : Option (Grid 12) := box27686_31_gram3187_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3187_run0_eq : (box27686_31_gram3185_right.bind (run row27686Orientation.signs 32 0x96b898b6867587a385a38573a3729671857153719731762198a032a0a9402130321032a721a7617580a3a273a07380739143a07287a175a1a471a371437170317621)) = box27686_31_gram3187_run0 := by decide +kernel

private def box27686_31_gram3187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3187_run0.bind (run row27686Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27686_31_gram3187_run32 : Option (Grid 12) := box27686_31_gram3187_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3187_run32_eq : (box27686_31_gram3187_run0.bind (run row27686Orientation.signs 1 0x96b8)) = box27686_31_gram3187_run32 := by decide +kernel

private theorem box27686_31_gram3187_run : box27686_31_gram3185_right.bind (run row27686Orientation.signs 33 0x96b898b6867587a385a38573a3729671857153719731762198a032a0a9402130321032a721a7617580a3a273a07380739143a07287a175a1a471a371437170317621) = box27686_31_gram3187_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x96b898b6867587a385a38573a3729671857153719731762198a032a0a9402130321032a721a7617580a3a273a07380739143a07287a175a1a471a371437170317621 box27686_31_gram3187_run0_eq (box27686_31_gram3187_run32_eq)

def box27686_31_gram3187 : Tree 12 := .close 33 0x96b898b6867587a385a38573a3729671857153719731762198a032a0a9402130321032a721a7617580a3a273a07380739143a07287a175a1a471a371437170317621
private theorem box27686_31_gram3187_checked : box27686_31_gram3187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3185_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3187_run (by decide +kernel)

def box27686_31_gram3185 : Tree 12 := .split 7 0x61758273217332a032a787a3a371 1 7 (-46737551794285) box27686_31_gram3186 box27686_31_gram3187
private theorem box27686_31_gram3185_checked : box27686_31_gram3185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3183_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3185_run box27686_31_gram3185_left_eq box27686_31_gram3185_right_eq box27686_31_gram3186_checked box27686_31_gram3187_checked

def box27686_31_gram3183 : Tree 12 := .split 21 0x2173762132a061a5a2732173a653765363527051503132a0a2735273a0739143a072a371537143717031 1 10 (136869301531349) box27686_31_gram3184 box27686_31_gram3185
private theorem box27686_31_gram3183_checked : box27686_31_gram3183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3182_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3183_run box27686_31_gram3183_left_eq box27686_31_gram3183_right_eq box27686_31_gram3184_checked box27686_31_gram3185_checked

private def box27686_31_gram3188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3182_right.bind (run row27686Orientation.signs 29 0x32a076216175a2732173762132a021a761a5a2732173a073a6537653635270515031403132a032a7a2735273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3188_run0 : Option (Grid 12) := box27686_31_gram3188_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3188_run0_eq : (box27686_31_gram3182_right.bind (run row27686Orientation.signs 29 0x32a076216175a2732173762132a021a761a5a2732173a073a6537653635270515031403132a032a7a2735273a0739143a072a371537143717031)) = box27686_31_gram3188_run0 := by decide +kernel

private theorem box27686_31_gram3188_run : box27686_31_gram3182_right.bind (run row27686Orientation.signs 29 0x32a076216175a2732173762132a021a761a5a2732173a073a6537653635270515031403132a032a7a2735273a0739143a072a371537143717031) = box27686_31_gram3188_run0 :=
  box27686_31_gram3188_run0_eq

private def box27686_31_gram3188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3188_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3188_left : Option (Grid 12) := box27686_31_gram3188_leftRows.map Grid.ofRows
private theorem box27686_31_gram3188_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3188_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3188_left := by decide +kernel

private def box27686_31_gram3188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3188_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3188_right : Option (Grid 12) := box27686_31_gram3188_rightRows.map Grid.ofRows
private theorem box27686_31_gram3188_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3188_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3188_right := by decide +kernel

private def box27686_31_gram3189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3188_left.bind (run row27686Orientation.signs 32 0x862186b996b898b66175819382732173967182618621762198a032a0a94086b996b898b6617582739671a05150318621762198a032a0a940974021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram3189_run0 : Option (Grid 12) := box27686_31_gram3189_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3189_run0_eq : (box27686_31_gram3188_left.bind (run row27686Orientation.signs 32 0x862186b996b898b66175819382732173967182618621762198a032a0a94086b996b898b6617582739671a05150318621762198a032a0a940974021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a150a1a471a371)) = box27686_31_gram3189_run0 := by decide +kernel

private def box27686_31_gram3189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3189_run0.bind (run row27686Orientation.signs 26 0x862186b996b898b66175819382732173967182618621762198a032a0a94086b996b898b6617582739671a05150318621762198a0))).map Grid.toRows)
private def box27686_31_gram3189_run32 : Option (Grid 12) := box27686_31_gram3189_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3189_run32_eq : (box27686_31_gram3189_run0.bind (run row27686Orientation.signs 26 0x862186b996b898b66175819382732173967182618621762198a032a0a94086b996b898b6617582739671a05150318621762198a0)) = box27686_31_gram3189_run32 := by decide +kernel

private theorem box27686_31_gram3189_run : box27686_31_gram3188_left.bind (run row27686Orientation.signs 58 0x862186b996b898b66175819382732173967182618621762198a032a0a94086b996b898b6617582739671a05150318621762198a032a0a940974021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a150a1a471a371) = box27686_31_gram3189_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x862186b996b898b66175819382732173967182618621762198a032a0a94086b996b898b6617582739671a05150318621762198a032a0a940974021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a150a1a471a371 box27686_31_gram3189_run0_eq (box27686_31_gram3189_run32_eq)

def box27686_31_gram3189 : Tree 12 := .close 58 0x862186b996b898b66175819382732173967182618621762198a032a0a94086b996b898b6617582739671a05150318621762198a032a0a940974021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a150a1a471a371
private theorem box27686_31_gram3189_checked : box27686_31_gram3189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3188_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3189_run (by decide +kernel)

private def box27686_31_gram3190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3188_right.bind (run row27686Orientation.signs 32 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671a6218621762198a032a0a9409740213086b996b821a798b661a587a382a380a3a2738173807370a2a37287a182a1a6719671a0515031a6218621762198a032a0a9409740213021a7617587a3a27382738173a07380739753a37282a1537170519541762132a0213032a721a7617587a3a273a07387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram3190_run0 : Option (Grid 12) := box27686_31_gram3190_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3190_run0_eq : (box27686_31_gram3188_right.bind (run row27686Orientation.signs 32 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671a6218621762198a032a0a9409740213086b996b821a798b661a587a382a380a3a2738173807370a2a37287a182a1a6719671a0515031a6218621762198a032a0a9409740213021a7617587a3a27382738173a07380739753a37282a1537170519541762132a0213032a721a7617587a3a273a07387a175a154a150a1a471a371)) = box27686_31_gram3190_run0 := by decide +kernel

private def box27686_31_gram3190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3190_run0.bind (run row27686Orientation.signs 32 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671a6218621762198a032a0a9409740213086b996b821a798b661a587a382a380a3a2738173807370a2a37287a182a1a6719671a0515031a6218621762198a032a0))).map Grid.toRows)
private def box27686_31_gram3190_run32 : Option (Grid 12) := box27686_31_gram3190_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3190_run32_eq : (box27686_31_gram3190_run0.bind (run row27686Orientation.signs 32 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671a6218621762198a032a0a9409740213086b996b821a798b661a587a382a380a3a2738173807370a2a37287a182a1a6719671a0515031a6218621762198a032a0)) = box27686_31_gram3190_run32 := by decide +kernel

private def box27686_31_gram3190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3190_run32.bind (run row27686Orientation.signs 24 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671))).map Grid.toRows)
private def box27686_31_gram3190_run64 : Option (Grid 12) := box27686_31_gram3190_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3190_run64_eq : (box27686_31_gram3190_run32.bind (run row27686Orientation.signs 24 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671)) = box27686_31_gram3190_run64 := by decide +kernel

private theorem box27686_31_gram3190_run : box27686_31_gram3188_right.bind (run row27686Orientation.signs 88 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671a6218621762198a032a0a9409740213086b996b821a798b661a587a382a380a3a2738173807370a2a37287a182a1a6719671a0515031a6218621762198a032a0a9409740213021a7617587a3a27382738173a07380739753a37282a1537170519541762132a0213032a721a7617587a3a273a07387a175a154a150a1a471a371) = box27686_31_gram3190_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671a6218621762198a032a0a9409740213086b996b821a798b661a587a382a380a3a2738173807370a2a37287a182a1a6719671a0515031a6218621762198a032a0a9409740213021a7617587a3a27382738173a07380739753a37282a1537170519541762132a0213032a721a7617587a3a273a07387a175a154a150a1a471a371 box27686_31_gram3190_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671a6218621762198a032a0a9409740213086b996b821a798b661a587a382a380a3a2738173807370a2a37287a182a1a6719671a0515031a6218621762198a032a0 box27686_31_gram3190_run32_eq (box27686_31_gram3190_run64_eq))

def box27686_31_gram3190 : Tree 12 := .close 88 0x8176617587a375a381a371a3a382a3728132826132a0213086b996b821a798b661a582a3a2738173a37287a1a6719671a6218621762198a032a0a9409740213086b996b821a798b661a587a382a380a3a2738173807370a2a37287a182a1a6719671a0515031a6218621762198a032a0a9409740213021a7617587a3a27382738173a07380739753a37282a1537170519541762132a0213032a721a7617587a3a273a07387a175a154a150a1a471a371
private theorem box27686_31_gram3190_checked : box27686_31_gram3190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3188_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3190_run (by decide +kernel)

def box27686_31_gram3188 : Tree 12 := .split 29 0x32a076216175a2732173762132a021a761a5a2732173a073a6537653635270515031403132a032a7a2735273a0739143a072a371537143717031 1 10 (136869301531349) box27686_31_gram3189 box27686_31_gram3190
private theorem box27686_31_gram3188_checked : box27686_31_gram3188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3182_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3188_run box27686_31_gram3188_left_eq box27686_31_gram3188_right_eq box27686_31_gram3189_checked box27686_31_gram3190_checked

def box27686_31_gram3182 : Tree 12 := .split 6 0x50736372327075a154717031 3 7 (74960377582070) box27686_31_gram3183 box27686_31_gram3188
private theorem box27686_31_gram3182_checked : box27686_31_gram3182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3181_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3182_run box27686_31_gram3182_left_eq box27686_31_gram3182_right_eq box27686_31_gram3183_checked box27686_31_gram3188_checked

private def box27686_31_gram3191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3181_right.bind (run row27686Orientation.signs 23 0xa273217332a061a5a65376536352a0515031a273527363725371534132705043a07287a175a15471a37143717031))).map Grid.toRows)
private def box27686_31_gram3191_run0 : Option (Grid 12) := box27686_31_gram3191_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3191_run0_eq : (box27686_31_gram3181_right.bind (run row27686Orientation.signs 23 0xa273217332a061a5a65376536352a0515031a273527363725371534132705043a07287a175a15471a37143717031)) = box27686_31_gram3191_run0 := by decide +kernel

private theorem box27686_31_gram3191_run : box27686_31_gram3181_right.bind (run row27686Orientation.signs 23 0xa273217332a061a5a65376536352a0515031a273527363725371534132705043a07287a175a15471a37143717031) = box27686_31_gram3191_run0 :=
  box27686_31_gram3191_run0_eq

private def box27686_31_gram3191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3191_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3191_left : Option (Grid 12) := box27686_31_gram3191_leftRows.map Grid.ofRows
private theorem box27686_31_gram3191_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3191_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3191_left := by decide +kernel

private def box27686_31_gram3191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3191_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3191_right : Option (Grid 12) := box27686_31_gram3191_rightRows.map Grid.ofRows
private theorem box27686_31_gram3191_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3191_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3191_right := by decide +kernel

private def box27686_31_gram3192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3191_left.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b696756175862176216321984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a37232a032a7a273a073a072a37153717031762132a0))).map Grid.toRows)
private def box27686_31_gram3192_run0 : Option (Grid 12) := box27686_31_gram3192_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3192_run0_eq : (box27686_31_gram3191_left.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b696756175862176216321984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a37232a032a7a273a073a072a37153717031762132a0)) = box27686_31_gram3192_run0 := by decide +kernel

private def box27686_31_gram3192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3192_run0.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b696756175862176216321984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a76175))).map Grid.toRows)
private def box27686_31_gram3192_run32 : Option (Grid 12) := box27686_31_gram3192_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3192_run32_eq : (box27686_31_gram3192_run0.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b696756175862176216321984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a76175)) = box27686_31_gram3192_run32 := by decide +kernel

private def box27686_31_gram3192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3192_run32.bind (run row27686Orientation.signs 7 0x7632768186b963b996b8b39898b6))).map Grid.toRows)
private def box27686_31_gram3192_run64 : Option (Grid 12) := box27686_31_gram3192_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3192_run64_eq : (box27686_31_gram3192_run32.bind (run row27686Orientation.signs 7 0x7632768186b963b996b8b39898b6)) = box27686_31_gram3192_run64 := by decide +kernel

private theorem box27686_31_gram3192_run : box27686_31_gram3191_left.bind (run row27686Orientation.signs 71 0x7632768186b963b996b8b39898b696756175862176216321984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a37232a032a7a273a073a072a37153717031762132a0) = box27686_31_gram3192_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x7632768186b963b996b8b39898b696756175862176216321984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a37232a032a7a273a073a072a37153717031762132a0 box27686_31_gram3192_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x7632768186b963b996b8b39898b696756175862176216321984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a76175 box27686_31_gram3192_run32_eq (box27686_31_gram3192_run64_eq))

def box27686_31_gram3192 : Tree 12 := .close 71 0x7632768186b963b996b8b39898b696756175862176216321984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a37232a032a7a273a073a072a37153717031762132a0
private theorem box27686_31_gram3192_checked : box27686_31_gram3192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3191_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3192_run (by decide +kernel)

private def box27686_31_gram3193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3191_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba8696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a3724031762132a0213043a732a7617587a3a273a372a072a3717031762132a0))).map Grid.toRows)
private def box27686_31_gram3193_run0 : Option (Grid 12) := box27686_31_gram3193_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3193_run0_eq : (box27686_31_gram3191_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba8696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a3724031762132a0213043a732a7617587a3a273a372a072a3717031762132a0)) = box27686_31_gram3193_run0 := by decide +kernel

private def box27686_31_gram3193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3193_run0.bind (run row27686Orientation.signs 8 0x63b996b898b6b3a6ba8696a3a6218621))).map Grid.toRows)
private def box27686_31_gram3193_run32 : Option (Grid 12) := box27686_31_gram3193_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3193_run32_eq : (box27686_31_gram3193_run0.bind (run row27686Orientation.signs 8 0x63b996b898b6b3a6ba8696a3a6218621)) = box27686_31_gram3193_run32 := by decide +kernel

private theorem box27686_31_gram3193_run : box27686_31_gram3191_right.bind (run row27686Orientation.signs 40 0x63b996b898b6b3a6ba8696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a3724031762132a0213043a732a7617587a3a273a372a072a3717031762132a0) = box27686_31_gram3193_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b898b6b3a6ba8696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a3724031762132a0213043a732a7617587a3a273a372a072a3717031762132a0 box27686_31_gram3193_run0_eq (box27686_31_gram3193_run32_eq)

def box27686_31_gram3193 : Tree 12 := .close 40 0x63b996b898b6b3a6ba8696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a3724031762132a0213043a732a7617587a3a273a372a072a3717031762132a0
private theorem box27686_31_gram3193_checked : box27686_31_gram3193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3191_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3193_run (by decide +kernel)

def box27686_31_gram3191 : Tree 12 := .split 23 0xa273217332a061a5a65376536352a0515031a273527363725371534132705043a07287a175a15471a37143717031 3 7 (74960377582070) box27686_31_gram3192 box27686_31_gram3193
private theorem box27686_31_gram3191_checked : box27686_31_gram3191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3181_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3191_run box27686_31_gram3191_left_eq box27686_31_gram3191_right_eq box27686_31_gram3192_checked box27686_31_gram3193_checked

def box27686_31_gram3181 : Tree 12 := .split 4 0x43a754a1a471a371 1 7 (-41300402572187) box27686_31_gram3182 box27686_31_gram3191
theorem box27686_31_gram3181_checked : box27686_31_gram3181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3165_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3181_run box27686_31_gram3181_left_eq box27686_31_gram3181_right_eq box27686_31_gram3182_checked box27686_31_gram3191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
