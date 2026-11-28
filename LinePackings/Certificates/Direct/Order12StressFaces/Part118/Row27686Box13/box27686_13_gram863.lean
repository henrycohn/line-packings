module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram851_right.bind (run row27686Orientation.signs 3 0xa34175a1a941))).map Grid.toRows)
private def box27686_13_gram863_run0 : Option (Grid 12) := box27686_13_gram863_run0Rows.map Grid.ofRows
private theorem box27686_13_gram863_run0_eq : (box27686_13_gram851_right.bind (run row27686Orientation.signs 3 0xa34175a1a941)) = box27686_13_gram863_run0 := by decide +kernel

private theorem box27686_13_gram863_run : box27686_13_gram851_right.bind (run row27686Orientation.signs 3 0xa34175a1a941) = box27686_13_gram863_run0 :=
  box27686_13_gram863_run0_eq

private def box27686_13_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram863_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram863_left : Option (Grid 12) := box27686_13_gram863_leftRows.map Grid.ofRows
private theorem box27686_13_gram863_left_eq : splitChild? row27686Orientation.signs box27686_13_gram863_run0 0 0 3 7 (26675891256843) false = box27686_13_gram863_left := by decide +kernel

private def box27686_13_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram863_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram863_right : Option (Grid 12) := box27686_13_gram863_rightRows.map Grid.ofRows
private theorem box27686_13_gram863_right_eq : splitChild? row27686Orientation.signs box27686_13_gram863_run0 0 0 3 7 (26675891256843) true = box27686_13_gram863_right := by decide +kernel

private theorem box27686_13_gram864_run : box27686_13_gram863_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram863_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram863_left

private def box27686_13_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram863_left 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram864_left : Option (Grid 12) := box27686_13_gram864_leftRows.map Grid.ofRows
private theorem box27686_13_gram864_left_eq : splitChild? row27686Orientation.signs box27686_13_gram863_left 0 0 1 7 (-78657869258932) false = box27686_13_gram864_left := by decide +kernel

private def box27686_13_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram863_left 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram864_right : Option (Grid 12) := box27686_13_gram864_rightRows.map Grid.ofRows
private theorem box27686_13_gram864_right_eq : splitChild? row27686Orientation.signs box27686_13_gram863_left 0 0 1 7 (-78657869258932) true = box27686_13_gram864_right := by decide +kernel

private def box27686_13_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram864_left.bind (run row27686Orientation.signs 16 0x84939871914087a321735073637297315031403132709143a471537143717031))).map Grid.toRows)
private def box27686_13_gram865_run0 : Option (Grid 12) := box27686_13_gram865_run0Rows.map Grid.ofRows
private theorem box27686_13_gram865_run0_eq : (box27686_13_gram864_left.bind (run row27686Orientation.signs 16 0x84939871914087a321735073637297315031403132709143a471537143717031)) = box27686_13_gram865_run0 := by decide +kernel

private theorem box27686_13_gram865_run : box27686_13_gram864_left.bind (run row27686Orientation.signs 16 0x84939871914087a321735073637297315031403132709143a471537143717031) = box27686_13_gram865_run0 :=
  box27686_13_gram865_run0_eq

private def box27686_13_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram865_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram865_left : Option (Grid 12) := box27686_13_gram865_leftRows.map Grid.ofRows
private theorem box27686_13_gram865_left_eq : splitChild? row27686Orientation.signs box27686_13_gram865_run0 0 0 1 10 (148321177565173) false = box27686_13_gram865_left := by decide +kernel

private def box27686_13_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram865_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram865_right : Option (Grid 12) := box27686_13_gram865_rightRows.map Grid.ofRows
private theorem box27686_13_gram865_right_eq : splitChild? row27686Orientation.signs box27686_13_gram865_run0 0 0 1 10 (148321177565173) true = box27686_13_gram865_right := by decide +kernel

private def box27686_13_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram865_left.bind (run row27686Orientation.signs 32 0x7062769160916081967186b996b861a598739671a6218621914061a590a382738173807376929671a05187415031a62192a0a940974061a597a387a392a390a38493a983a6537653635284715371a341a940984084a787a380a3a2735273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_13_gram866_run0 : Option (Grid 12) := box27686_13_gram866_run0Rows.map Grid.ofRows
private theorem box27686_13_gram866_run0_eq : (box27686_13_gram865_left.bind (run row27686Orientation.signs 32 0x7062769160916081967186b996b861a598739671a6218621914061a590a382738173807376929671a05187415031a62192a0a940974061a597a387a392a390a38493a983a6537653635284715371a341a940984084a787a380a3a2735273a07375a1a471a371a341)) = box27686_13_gram866_run0 := by decide +kernel

private def box27686_13_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram866_run0.bind (run row27686Orientation.signs 20 0x7062769160916081967186b996b861a598739671a6218621914061a590a382738173807376929671))).map Grid.toRows)
private def box27686_13_gram866_run32 : Option (Grid 12) := box27686_13_gram866_run32Rows.map Grid.ofRows
private theorem box27686_13_gram866_run32_eq : (box27686_13_gram866_run0.bind (run row27686Orientation.signs 20 0x7062769160916081967186b996b861a598739671a6218621914061a590a382738173807376929671)) = box27686_13_gram866_run32 := by decide +kernel

private theorem box27686_13_gram866_run : box27686_13_gram865_left.bind (run row27686Orientation.signs 52 0x7062769160916081967186b996b861a598739671a6218621914061a590a382738173807376929671a05187415031a62192a0a940974061a597a387a392a390a38493a983a6537653635284715371a341a940984084a787a380a3a2735273a07375a1a471a371a341) = box27686_13_gram866_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x7062769160916081967186b996b861a598739671a6218621914061a590a382738173807376929671a05187415031a62192a0a940974061a597a387a392a390a38493a983a6537653635284715371a341a940984084a787a380a3a2735273a07375a1a471a371a341 box27686_13_gram866_run0_eq (box27686_13_gram866_run32_eq)

def box27686_13_gram866 : Tree 12 := .close 52 0x7062769160916081967186b996b861a598739671a6218621914061a590a382738173807376929671a05187415031a62192a0a940974061a597a387a392a390a38493a983a6537653635284715371a341a940984084a787a380a3a2735273a07375a1a471a371a341
private theorem box27686_13_gram866_checked : box27686_13_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram865_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram866_run (by decide +kernel)

private def box27686_13_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram865_right.bind (run row27686Orientation.signs 32 0x97659574975476a375a3a693a3826372976295627691967192618261974086b996b898b661a592a390a39671a651a62186217621632192a0a940974061a590a39873a27382735273217376a282a1a0515031a62132a0a94098409740914061a587a390a38493a2732173a0738073a6536352847154715371a34132a0a940984084a7a67587a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram867_run0 : Option (Grid 12) := box27686_13_gram867_run0Rows.map Grid.ofRows
private theorem box27686_13_gram867_run0_eq : (box27686_13_gram865_right.bind (run row27686Orientation.signs 32 0x97659574975476a375a3a693a3826372976295627691967192618261974086b996b898b661a592a390a39671a651a62186217621632192a0a940974061a590a39873a27382735273217376a282a1a0515031a62132a0a94098409740914061a587a390a38493a2732173a0738073a6536352847154715371a34132a0a940984084a7a67587a3a2735273a07375a1a471a051a341)) = box27686_13_gram867_run0 := by decide +kernel

private def box27686_13_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram867_run0.bind (run row27686Orientation.signs 32 0x97659574975476a375a3a693a3826372976295627691967192618261974086b996b898b661a592a390a39671a651a62186217621632192a0a940974061a590a39873a27382735273217376a282a1a0515031a621))).map Grid.toRows)
private def box27686_13_gram867_run32 : Option (Grid 12) := box27686_13_gram867_run32Rows.map Grid.ofRows
private theorem box27686_13_gram867_run32_eq : (box27686_13_gram867_run0.bind (run row27686Orientation.signs 32 0x97659574975476a375a3a693a3826372976295627691967192618261974086b996b898b661a592a390a39671a651a62186217621632192a0a940974061a590a39873a27382735273217376a282a1a0515031a621)) = box27686_13_gram867_run32 := by decide +kernel

private def box27686_13_gram867_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram867_run32.bind (run row27686Orientation.signs 10 0x97659574975476a375a3a693a382637297629562))).map Grid.toRows)
private def box27686_13_gram867_run64 : Option (Grid 12) := box27686_13_gram867_run64Rows.map Grid.ofRows
private theorem box27686_13_gram867_run64_eq : (box27686_13_gram867_run32.bind (run row27686Orientation.signs 10 0x97659574975476a375a3a693a382637297629562)) = box27686_13_gram867_run64 := by decide +kernel

private theorem box27686_13_gram867_run : box27686_13_gram865_right.bind (run row27686Orientation.signs 74 0x97659574975476a375a3a693a3826372976295627691967192618261974086b996b898b661a592a390a39671a651a62186217621632192a0a940974061a590a39873a27382735273217376a282a1a0515031a62132a0a94098409740914061a587a390a38493a2732173a0738073a6536352847154715371a34132a0a940984084a7a67587a3a2735273a07375a1a471a051a341) = box27686_13_gram867_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x97659574975476a375a3a693a3826372976295627691967192618261974086b996b898b661a592a390a39671a651a62186217621632192a0a940974061a590a39873a27382735273217376a282a1a0515031a62132a0a94098409740914061a587a390a38493a2732173a0738073a6536352847154715371a34132a0a940984084a7a67587a3a2735273a07375a1a471a051a341 box27686_13_gram867_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x97659574975476a375a3a693a3826372976295627691967192618261974086b996b898b661a592a390a39671a651a62186217621632192a0a940974061a590a39873a27382735273217376a282a1a0515031a621 box27686_13_gram867_run32_eq (box27686_13_gram867_run64_eq))

def box27686_13_gram867 : Tree 12 := .close 74 0x97659574975476a375a3a693a3826372976295627691967192618261974086b996b898b661a592a390a39671a651a62186217621632192a0a940974061a590a39873a27382735273217376a282a1a0515031a62132a0a94098409740914061a587a390a38493a2732173a0738073a6536352847154715371a34132a0a940984084a7a67587a3a2735273a07375a1a471a051a341
private theorem box27686_13_gram867_checked : box27686_13_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram865_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram867_run (by decide +kernel)

def box27686_13_gram865 : Tree 12 := .split 16 0x84939871914087a321735073637297315031403132709143a471537143717031 1 10 (148321177565173) box27686_13_gram866 box27686_13_gram867
private theorem box27686_13_gram865_checked : box27686_13_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram864_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram865_run box27686_13_gram865_left_eq box27686_13_gram865_right_eq box27686_13_gram866_checked box27686_13_gram867_checked

private def box27686_13_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram864_right.bind (run row27686Orientation.signs 32 0x61a5a273217376a25041a621321061a521735471a621a940321061a575a3a273217332108493217398403210849321738073a65363529840321084a787a352732173a07380736372a34150314031327087a3914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_13_gram868_run0 : Option (Grid 12) := box27686_13_gram868_run0Rows.map Grid.ofRows
private theorem box27686_13_gram868_run0_eq : (box27686_13_gram864_right.bind (run row27686Orientation.signs 32 0x61a5a273217376a25041a621321061a521735471a621a940321061a575a3a273217332108493217398403210849321738073a65363529840321084a787a352732173a07380736372a34150314031327087a3914387a175a1a471a371537143717031)) = box27686_13_gram868_run0 := by decide +kernel

private def box27686_13_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram868_run0.bind (run row27686Orientation.signs 17 0x61a5a273217376a25041a621321061a521735471a621a940321061a575a3a2732173))).map Grid.toRows)
private def box27686_13_gram868_run32 : Option (Grid 12) := box27686_13_gram868_run32Rows.map Grid.ofRows
private theorem box27686_13_gram868_run32_eq : (box27686_13_gram868_run0.bind (run row27686Orientation.signs 17 0x61a5a273217376a25041a621321061a521735471a621a940321061a575a3a2732173)) = box27686_13_gram868_run32 := by decide +kernel

private theorem box27686_13_gram868_run : box27686_13_gram864_right.bind (run row27686Orientation.signs 49 0x61a5a273217376a25041a621321061a521735471a621a940321061a575a3a273217332108493217398403210849321738073a65363529840321084a787a352732173a07380736372a34150314031327087a3914387a175a1a471a371537143717031) = box27686_13_gram868_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61a5a273217376a25041a621321061a521735471a621a940321061a575a3a273217332108493217398403210849321738073a65363529840321084a787a352732173a07380736372a34150314031327087a3914387a175a1a471a371537143717031 box27686_13_gram868_run0_eq (box27686_13_gram868_run32_eq)

private def box27686_13_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram868_run32 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram868_left : Option (Grid 12) := box27686_13_gram868_leftRows.map Grid.ofRows
private theorem box27686_13_gram868_left_eq : splitChild? row27686Orientation.signs box27686_13_gram868_run32 0 0 1 10 (148321177565173) false = box27686_13_gram868_left := by decide +kernel

private def box27686_13_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram868_run32 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram868_right : Option (Grid 12) := box27686_13_gram868_rightRows.map Grid.ofRows
private theorem box27686_13_gram868_right_eq : splitChild? row27686Orientation.signs box27686_13_gram868_run32 0 0 1 10 (148321177565173) true = box27686_13_gram868_right := by decide +kernel

private def box27686_13_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram868_left.bind (run row27686Orientation.signs 32 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b996b898b661a592a390a38493a983a2738273527321739671a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a6217621a9409840974095409140321084a761a587a390a3a983a27321738073507387a175a1a471a371a051a341a6213210))).map Grid.toRows)
private def box27686_13_gram869_run0 : Option (Grid 12) := box27686_13_gram869_run0Rows.map Grid.ofRows
private theorem box27686_13_gram869_run0_eq : (box27686_13_gram868_left.bind (run row27686Orientation.signs 32 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b996b898b661a592a390a38493a983a2738273527321739671a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a6217621a9409840974095409140321084a761a587a390a3a983a27321738073507387a175a1a471a371a051a341a6213210)) = box27686_13_gram869_run0 := by decide +kernel

private def box27686_13_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram869_run0.bind (run row27686Orientation.signs 32 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b996b898b661a592a390a38493a983a2738273527321739671a05197415031a6218621762132a098409740914086b961a587a390a38493a983a273827321738073))).map Grid.toRows)
private def box27686_13_gram869_run32 : Option (Grid 12) := box27686_13_gram869_run32Rows.map Grid.ofRows
private theorem box27686_13_gram869_run32_eq : (box27686_13_gram869_run0.bind (run row27686Orientation.signs 32 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b996b898b661a592a390a38493a983a2738273527321739671a05197415031a6218621762132a098409740914086b961a587a390a38493a983a273827321738073)) = box27686_13_gram869_run32 := by decide +kernel

private def box27686_13_gram869_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram869_run32.bind (run row27686Orientation.signs 26 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b9))).map Grid.toRows)
private def box27686_13_gram869_run64 : Option (Grid 12) := box27686_13_gram869_run64Rows.map Grid.ofRows
private theorem box27686_13_gram869_run64_eq : (box27686_13_gram869_run32.bind (run row27686Orientation.signs 26 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b9)) = box27686_13_gram869_run64 := by decide +kernel

private theorem box27686_13_gram869_run : box27686_13_gram868_left.bind (run row27686Orientation.signs 90 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b996b898b661a592a390a38493a983a2738273527321739671a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a6217621a9409840974095409140321084a761a587a390a3a983a27321738073507387a175a1a471a371a051a341a6213210) = box27686_13_gram869_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b996b898b661a592a390a38493a983a2738273527321739671a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a6217621a9409840974095409140321084a761a587a390a3a983a27321738073507387a175a1a471a371a051a341a6213210 box27686_13_gram869_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b996b898b661a592a390a38493a983a2738273527321739671a05197415031a6218621762132a098409740914086b961a587a390a38493a983a273827321738073 box27686_13_gram869_run32_eq (box27686_13_gram869_run64_eq))

def box27686_13_gram869 : Tree 12 := .close 90 0x918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296718261632192a032a0a9409840974086b996b898b661a592a390a38493a983a2738273527321739671a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a6217621a9409840974095409140321084a761a587a390a3a983a27321738073507387a175a1a471a371a051a341a6213210
private theorem box27686_13_gram869_checked : box27686_13_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram868_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram869_run (by decide +kernel)

private def box27686_13_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram868_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671974186217621632132a098409740914086b961a590a38493a273827321738073914382a196718471a651a0519741a3414031a621762132a0a94098409740914084a743a761a5a67587a390a3a273a0738073507387a175a1a471a051a341a621))).map Grid.toRows)
private def box27686_13_gram870_run0 : Option (Grid 12) := box27686_13_gram870_run0Rows.map Grid.ofRows
private theorem box27686_13_gram870_run0_eq : (box27686_13_gram868_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671974186217621632132a098409740914086b961a590a38493a273827321738073914382a196718471a651a0519741a3414031a621762132a0a94098409740914084a743a761a5a67587a390a3a273a0738073507387a175a1a471a051a341a621)) = box27686_13_gram870_run0 := by decide +kernel

private def box27686_13_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram870_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69671974186217621632132a098409740914086b961a590a38493a273827321738073))).map Grid.toRows)
private def box27686_13_gram870_run32 : Option (Grid 12) := box27686_13_gram870_run32Rows.map Grid.ofRows
private theorem box27686_13_gram870_run32_eq : (box27686_13_gram870_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69671974186217621632132a098409740914086b961a590a38493a273827321738073)) = box27686_13_gram870_run32 := by decide +kernel

private theorem box27686_13_gram870_run : box27686_13_gram868_right.bind (run row27686Orientation.signs 53 0x63b996b8b39898b69671974186217621632132a098409740914086b961a590a38493a273827321738073914382a196718471a651a0519741a3414031a621762132a0a94098409740914084a743a761a5a67587a390a3a273a0738073507387a175a1a471a051a341a621) = box27686_13_gram870_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b69671974186217621632132a098409740914086b961a590a38493a273827321738073914382a196718471a651a0519741a3414031a621762132a0a94098409740914084a743a761a5a67587a390a3a273a0738073507387a175a1a471a051a341a621 box27686_13_gram870_run0_eq (box27686_13_gram870_run32_eq)

def box27686_13_gram870 : Tree 12 := .close 53 0x63b996b8b39898b69671974186217621632132a098409740914086b961a590a38493a273827321738073914382a196718471a651a0519741a3414031a621762132a0a94098409740914084a743a761a5a67587a390a3a273a0738073507387a175a1a471a051a341a621
private theorem box27686_13_gram870_checked : box27686_13_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram868_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram870_run (by decide +kernel)

def box27686_13_gram868 : Tree 12 := .split 49 0x61a5a273217376a25041a621321061a521735471a621a940321061a575a3a273217332108493217398403210849321738073a65363529840321084a787a352732173a07380736372a34150314031327087a3914387a175a1a471a371537143717031 1 10 (148321177565173) box27686_13_gram869 box27686_13_gram870
private theorem box27686_13_gram868_checked : box27686_13_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram864_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram868_run box27686_13_gram868_left_eq box27686_13_gram868_right_eq box27686_13_gram869_checked box27686_13_gram870_checked

def box27686_13_gram864 : Tree 12 := .split 0 0x0 1 7 (-78657869258932) box27686_13_gram865 box27686_13_gram868
private theorem box27686_13_gram864_checked : box27686_13_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram863_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram864_run box27686_13_gram864_left_eq box27686_13_gram864_right_eq box27686_13_gram865_checked box27686_13_gram868_checked

private def box27686_13_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram863_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_13_gram871_run0 : Option (Grid 12) := box27686_13_gram871_run0Rows.map Grid.ofRows
private theorem box27686_13_gram871_run0_eq : (box27686_13_gram863_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_13_gram871_run0 := by decide +kernel

private theorem box27686_13_gram871_run : box27686_13_gram863_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_13_gram871_run0 :=
  box27686_13_gram871_run0_eq

private def box27686_13_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram871_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram871_left : Option (Grid 12) := box27686_13_gram871_leftRows.map Grid.ofRows
private theorem box27686_13_gram871_left_eq : splitChild? row27686Orientation.signs box27686_13_gram871_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram871_left := by decide +kernel

private def box27686_13_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram871_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram871_right : Option (Grid 12) := box27686_13_gram871_rightRows.map Grid.ofRows
private theorem box27686_13_gram871_right_eq : splitChild? row27686Orientation.signs box27686_13_gram871_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram871_right := by decide +kernel

private def box27686_13_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram871_left.bind (run row27686Orientation.signs 23 0x9840847184a7879384939840974084a787a3849363725371a3419731403132709810807350739143a47143717031))).map Grid.toRows)
private def box27686_13_gram872_run0 : Option (Grid 12) := box27686_13_gram872_run0Rows.map Grid.ofRows
private theorem box27686_13_gram872_run0_eq : (box27686_13_gram871_left.bind (run row27686Orientation.signs 23 0x9840847184a7879384939840974084a787a3849363725371a3419731403132709810807350739143a47143717031)) = box27686_13_gram872_run0 := by decide +kernel

private theorem box27686_13_gram872_run : box27686_13_gram871_left.bind (run row27686Orientation.signs 23 0x9840847184a7879384939840974084a787a3849363725371a3419731403132709810807350739143a47143717031) = box27686_13_gram872_run0 :=
  box27686_13_gram872_run0_eq

private def box27686_13_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram872_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram872_left : Option (Grid 12) := box27686_13_gram872_leftRows.map Grid.ofRows
private theorem box27686_13_gram872_left_eq : splitChild? row27686Orientation.signs box27686_13_gram872_run0 0 0 1 10 (148321177565173) false = box27686_13_gram872_left := by decide +kernel

private def box27686_13_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram872_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram872_right : Option (Grid 12) := box27686_13_gram872_rightRows.map Grid.ofRows
private theorem box27686_13_gram872_right_eq : splitChild? row27686Orientation.signs box27686_13_gram872_run0 0 0 1 10 (148321177565173) true = box27686_13_gram872_right := by decide +kernel

private def box27686_13_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram872_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba92b79292a0b3a9b398b2659873b573b792a9409740b398b79497a392a390a3a9839873a2735273a34192a0a94087a3a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_13_gram873_run0 : Option (Grid 12) := box27686_13_gram873_run0Rows.map Grid.ofRows
private theorem box27686_13_gram873_run0_eq : (box27686_13_gram872_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba92b79292a0b3a9b398b2659873b573b792a9409740b398b79497a392a390a3a9839873a2735273a34192a0a94087a3a07375a1a471a371a051a341)) = box27686_13_gram873_run0 := by decide +kernel

private def box27686_13_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram873_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_13_gram873_run32 : Option (Grid 12) := box27686_13_gram873_run32Rows.map Grid.ofRows
private theorem box27686_13_gram873_run32_eq : (box27686_13_gram873_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_13_gram873_run32 := by decide +kernel

private theorem box27686_13_gram873_run : box27686_13_gram872_left.bind (run row27686Orientation.signs 33 0x52b6b2a3b573ba92b79292a0b3a9b398b2659873b573b792a9409740b398b79497a392a390a3a9839873a2735273a34192a0a94087a3a07375a1a471a371a051a341) = box27686_13_gram873_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b573ba92b79292a0b3a9b398b2659873b573b792a9409740b398b79497a392a390a3a9839873a2735273a34192a0a94087a3a07375a1a471a371a051a341 box27686_13_gram873_run0_eq (box27686_13_gram873_run32_eq)

def box27686_13_gram873 : Tree 12 := .close 33 0x52b6b2a3b573ba92b79292a0b3a9b398b2659873b573b792a9409740b398b79497a392a390a3a9839873a2735273a34192a0a94087a3a07375a1a471a371a051a341
private theorem box27686_13_gram873_checked : box27686_13_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram872_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram873_run (by decide +kernel)

private def box27686_13_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram872_right.bind (run row27686Orientation.signs 32 0x409884a798b687329671826186217621974086b961a582a390a398738273217380739671a651a621762132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram874_run0 : Option (Grid 12) := box27686_13_gram874_run0Rows.map Grid.ofRows
private theorem box27686_13_gram874_run0_eq : (box27686_13_gram872_right.bind (run row27686Orientation.signs 32 0x409884a798b687329671826186217621974086b961a582a390a398738273217380739671a651a621762132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341)) = box27686_13_gram874_run0 := by decide +kernel

private def box27686_13_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram874_run0.bind (run row27686Orientation.signs 26 0x409884a798b687329671826186217621974086b961a582a390a398738273217380739671a651a621762132a0a9409740914061a5))).map Grid.toRows)
private def box27686_13_gram874_run32 : Option (Grid 12) := box27686_13_gram874_run32Rows.map Grid.ofRows
private theorem box27686_13_gram874_run32_eq : (box27686_13_gram874_run0.bind (run row27686Orientation.signs 26 0x409884a798b687329671826186217621974086b961a582a390a398738273217380739671a651a621762132a0a9409740914061a5)) = box27686_13_gram874_run32 := by decide +kernel

private theorem box27686_13_gram874_run : box27686_13_gram872_right.bind (run row27686Orientation.signs 58 0x409884a798b687329671826186217621974086b961a582a390a398738273217380739671a651a621762132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341) = box27686_13_gram874_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409884a798b687329671826186217621974086b961a582a390a398738273217380739671a651a621762132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341 box27686_13_gram874_run0_eq (box27686_13_gram874_run32_eq)

def box27686_13_gram874 : Tree 12 := .close 58 0x409884a798b687329671826186217621974086b961a582a390a398738273217380739671a651a621762132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341
private theorem box27686_13_gram874_checked : box27686_13_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram872_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram874_run (by decide +kernel)

def box27686_13_gram872 : Tree 12 := .split 23 0x9840847184a7879384939840974084a787a3849363725371a3419731403132709810807350739143a47143717031 1 10 (148321177565173) box27686_13_gram873 box27686_13_gram874
private theorem box27686_13_gram872_checked : box27686_13_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram871_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram872_run box27686_13_gram872_left_eq box27686_13_gram872_right_eq box27686_13_gram873_checked box27686_13_gram874_checked

private def box27686_13_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram871_right.bind (run row27686Orientation.signs 32 0x61a5a621762161a576a2a62161a55031a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a341973140313270914387a175a1a471537143717031))).map Grid.toRows)
private def box27686_13_gram875_run0 : Option (Grid 12) := box27686_13_gram875_run0Rows.map Grid.ofRows
private theorem box27686_13_gram875_run0_eq : (box27686_13_gram871_right.bind (run row27686Orientation.signs 32 0x61a5a621762161a576a2a62161a55031a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a341973140313270914387a175a1a471537143717031)) = box27686_13_gram875_run0 := by decide +kernel

private def box27686_13_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram875_run0.bind (run row27686Orientation.signs 8 0x61a5a621762161a576a2a62161a55031))).map Grid.toRows)
private def box27686_13_gram875_run32 : Option (Grid 12) := box27686_13_gram875_run32Rows.map Grid.ofRows
private theorem box27686_13_gram875_run32_eq : (box27686_13_gram875_run0.bind (run row27686Orientation.signs 8 0x61a5a621762161a576a2a62161a55031)) = box27686_13_gram875_run32 := by decide +kernel

private theorem box27686_13_gram875_run : box27686_13_gram871_right.bind (run row27686Orientation.signs 40 0x61a5a621762161a576a2a62161a55031a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a341973140313270914387a175a1a471537143717031) = box27686_13_gram875_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a621762161a576a2a62161a55031a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a341973140313270914387a175a1a471537143717031 box27686_13_gram875_run0_eq (box27686_13_gram875_run32_eq)

private def box27686_13_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram875_run32 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram875_left : Option (Grid 12) := box27686_13_gram875_leftRows.map Grid.ofRows
private theorem box27686_13_gram875_left_eq : splitChild? row27686Orientation.signs box27686_13_gram875_run32 0 0 1 10 (148321177565173) false = box27686_13_gram875_left := by decide +kernel

private def box27686_13_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram875_run32 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram875_right : Option (Grid 12) := box27686_13_gram875_rightRows.map Grid.ofRows
private theorem box27686_13_gram875_right_eq : splitChild? row27686Orientation.signs box27686_13_gram875_run32 0 0 1 10 (148321177565173) true = box27686_13_gram875_right := by decide +kernel

private def box27686_13_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram875_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a073a3828732967182618621762132a098409740914086b961a597a390a38493a983a27382732173807396718471a341a62132a0a94098409740914084a761a587a390a380a3a983a273a073807387a182a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_13_gram876_run0 : Option (Grid 12) := box27686_13_gram876_run0Rows.map Grid.ofRows
private theorem box27686_13_gram876_run0_eq : (box27686_13_gram875_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a073a3828732967182618621762132a098409740914086b961a597a390a38493a983a27382732173807396718471a341a62132a0a94098409740914084a761a587a390a380a3a983a273a073807387a182a1a471a371a051a341a621)) = box27686_13_gram876_run0 := by decide +kernel

private def box27686_13_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram876_run0.bind (run row27686Orientation.signs 19 0x409884a798b687a380a3a073a3828732967182618621762132a098409740914086b961a597a3))).map Grid.toRows)
private def box27686_13_gram876_run32 : Option (Grid 12) := box27686_13_gram876_run32Rows.map Grid.ofRows
private theorem box27686_13_gram876_run32_eq : (box27686_13_gram876_run0.bind (run row27686Orientation.signs 19 0x409884a798b687a380a3a073a3828732967182618621762132a098409740914086b961a597a3)) = box27686_13_gram876_run32 := by decide +kernel

private theorem box27686_13_gram876_run : box27686_13_gram875_left.bind (run row27686Orientation.signs 51 0x409884a798b687a380a3a073a3828732967182618621762132a098409740914086b961a597a390a38493a983a27382732173807396718471a341a62132a0a94098409740914084a761a587a390a380a3a983a273a073807387a182a1a471a371a051a341a621) = box27686_13_gram876_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409884a798b687a380a3a073a3828732967182618621762132a098409740914086b961a597a390a38493a983a27382732173807396718471a341a62132a0a94098409740914084a761a587a390a380a3a983a273a073807387a182a1a471a371a051a341a621 box27686_13_gram876_run0_eq (box27686_13_gram876_run32_eq)

def box27686_13_gram876 : Tree 12 := .close 51 0x409884a798b687a380a3a073a3828732967182618621762132a098409740914086b961a597a390a38493a983a27382732173807396718471a341a62132a0a94098409740914084a761a587a390a380a3a983a273a073807387a182a1a471a371a051a341a621
private theorem box27686_13_gram876_checked : box27686_13_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram875_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram876_run (by decide +kernel)

private def box27686_13_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram875_right.bind (run row27686Orientation.signs 32 0x96b898b6987387329671826197318621762198409740914086b961a58493827321739143967184714031a62132a098409740914084a743a761a587a390a380a3a273a073a471a651a051a341))).map Grid.toRows)
private def box27686_13_gram877_run0 : Option (Grid 12) := box27686_13_gram877_run0Rows.map Grid.ofRows
private theorem box27686_13_gram877_run0_eq : (box27686_13_gram875_right.bind (run row27686Orientation.signs 32 0x96b898b6987387329671826197318621762198409740914086b961a58493827321739143967184714031a62132a098409740914084a743a761a587a390a380a3a273a073a471a651a051a341)) = box27686_13_gram877_run0 := by decide +kernel

private def box27686_13_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram877_run0.bind (run row27686Orientation.signs 6 0x96b898b69873873296718261))).map Grid.toRows)
private def box27686_13_gram877_run32 : Option (Grid 12) := box27686_13_gram877_run32Rows.map Grid.ofRows
private theorem box27686_13_gram877_run32_eq : (box27686_13_gram877_run0.bind (run row27686Orientation.signs 6 0x96b898b69873873296718261)) = box27686_13_gram877_run32 := by decide +kernel

private theorem box27686_13_gram877_run : box27686_13_gram875_right.bind (run row27686Orientation.signs 38 0x96b898b6987387329671826197318621762198409740914086b961a58493827321739143967184714031a62132a098409740914084a743a761a587a390a380a3a273a073a471a651a051a341) = box27686_13_gram877_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b6987387329671826197318621762198409740914086b961a58493827321739143967184714031a62132a098409740914084a743a761a587a390a380a3a273a073a471a651a051a341 box27686_13_gram877_run0_eq (box27686_13_gram877_run32_eq)

def box27686_13_gram877 : Tree 12 := .close 38 0x96b898b6987387329671826197318621762198409740914086b961a58493827321739143967184714031a62132a098409740914084a743a761a587a390a380a3a273a073a471a651a051a341
private theorem box27686_13_gram877_checked : box27686_13_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram875_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram877_run (by decide +kernel)

def box27686_13_gram875 : Tree 12 := .split 40 0x61a5a621762161a576a2a62161a55031a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a341973140313270914387a175a1a471537143717031 1 10 (148321177565173) box27686_13_gram876 box27686_13_gram877
private theorem box27686_13_gram875_checked : box27686_13_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram871_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram875_run box27686_13_gram875_left_eq box27686_13_gram875_right_eq box27686_13_gram876_checked box27686_13_gram877_checked

def box27686_13_gram871 : Tree 12 := .split 1 0x87a3 1 7 (-78657869258932) box27686_13_gram872 box27686_13_gram875
private theorem box27686_13_gram871_checked : box27686_13_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram863_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram871_run box27686_13_gram871_left_eq box27686_13_gram871_right_eq box27686_13_gram872_checked box27686_13_gram875_checked

def box27686_13_gram863 : Tree 12 := .split 3 0xa34175a1a941 3 7 (26675891256843) box27686_13_gram864 box27686_13_gram871
theorem box27686_13_gram863_checked : box27686_13_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram851_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram863_run box27686_13_gram863_left_eq box27686_13_gram863_right_eq box27686_13_gram864_checked box27686_13_gram871_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
