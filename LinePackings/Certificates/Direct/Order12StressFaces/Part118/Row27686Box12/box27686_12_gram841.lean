module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram831_right.bind (run row27686Orientation.signs 3 0x75a1a941a341))).map Grid.toRows)
private def box27686_12_gram841_run0 : Option (Grid 12) := box27686_12_gram841_run0Rows.map Grid.ofRows
private theorem box27686_12_gram841_run0_eq : (box27686_12_gram831_right.bind (run row27686Orientation.signs 3 0x75a1a941a341)) = box27686_12_gram841_run0 := by decide +kernel

private theorem box27686_12_gram841_run : box27686_12_gram831_right.bind (run row27686Orientation.signs 3 0x75a1a941a341) = box27686_12_gram841_run0 :=
  box27686_12_gram841_run0_eq

private def box27686_12_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram841_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram841_left : Option (Grid 12) := box27686_12_gram841_leftRows.map Grid.ofRows
private theorem box27686_12_gram841_left_eq : splitChild? row27686Orientation.signs box27686_12_gram841_run0 0 0 3 7 (26281139228100) false = box27686_12_gram841_left := by decide +kernel

private def box27686_12_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram841_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram841_right : Option (Grid 12) := box27686_12_gram841_rightRows.map Grid.ofRows
private theorem box27686_12_gram841_right_eq : splitChild? row27686Orientation.signs box27686_12_gram841_run0 0 0 3 7 (26281139228100) true = box27686_12_gram841_right := by decide +kernel

private theorem box27686_12_gram842_run : box27686_12_gram841_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram841_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram841_left

private def box27686_12_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram841_left 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram842_left : Option (Grid 12) := box27686_12_gram842_leftRows.map Grid.ofRows
private theorem box27686_12_gram842_left_eq : splitChild? row27686Orientation.signs box27686_12_gram841_left 0 0 1 7 (-78228204475853) false = box27686_12_gram842_left := by decide +kernel

private def box27686_12_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram841_left 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram842_right : Option (Grid 12) := box27686_12_gram842_rightRows.map Grid.ofRows
private theorem box27686_12_gram842_right_eq : splitChild? row27686Orientation.signs box27686_12_gram841_left 0 0 1 7 (-78228204475853) true = box27686_12_gram842_right := by decide +kernel

private def box27686_12_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram842_left.bind (run row27686Orientation.signs 21 0x849398408493807384a787a321736372a3419731503140313270985395439143a4715471537143717031))).map Grid.toRows)
private def box27686_12_gram843_run0 : Option (Grid 12) := box27686_12_gram843_run0Rows.map Grid.ofRows
private theorem box27686_12_gram843_run0_eq : (box27686_12_gram842_left.bind (run row27686Orientation.signs 21 0x849398408493807384a787a321736372a3419731503140313270985395439143a4715471537143717031)) = box27686_12_gram843_run0 := by decide +kernel

private theorem box27686_12_gram843_run : box27686_12_gram842_left.bind (run row27686Orientation.signs 21 0x849398408493807384a787a321736372a3419731503140313270985395439143a4715471537143717031) = box27686_12_gram843_run0 :=
  box27686_12_gram843_run0_eq

private def box27686_12_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram843_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram843_left : Option (Grid 12) := box27686_12_gram843_leftRows.map Grid.ofRows
private theorem box27686_12_gram843_left_eq : splitChild? row27686Orientation.signs box27686_12_gram843_run0 0 0 1 10 (148025120143701) false = box27686_12_gram843_left := by decide +kernel

private def box27686_12_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram843_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram843_right : Option (Grid 12) := box27686_12_gram843_rightRows.map Grid.ofRows
private theorem box27686_12_gram843_right_eq : splitChild? row27686Orientation.signs box27686_12_gram843_run0 0 0 1 10 (148025120143701) true = box27686_12_gram843_right := by decide +kernel

private def box27686_12_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram843_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862196b861a5987382738173769296718741a621862192a0a9409740914061a597a387a392a390a38493a983a2738273a6537653635284715371a341a940984084a787a35273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_12_gram844_run0 : Option (Grid 12) := box27686_12_gram844_run0Rows.map Grid.ofRows
private theorem box27686_12_gram844_run0_eq : (box27686_12_gram843_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862196b861a5987382738173769296718741a621862192a0a9409740914061a597a387a392a390a38493a983a2738273a6537653635284715371a341a940984084a787a35273a07375a1a471a371a341)) = box27686_12_gram844_run0 := by decide +kernel

private def box27686_12_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram844_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69671862196b861a598738273817376929671))).map Grid.toRows)
private def box27686_12_gram844_run32 : Option (Grid 12) := box27686_12_gram844_run32Rows.map Grid.ofRows
private theorem box27686_12_gram844_run32_eq : (box27686_12_gram844_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69671862196b861a598738273817376929671)) = box27686_12_gram844_run32 := by decide +kernel

private theorem box27686_12_gram844_run : box27686_12_gram843_left.bind (run row27686Orientation.signs 44 0x86b996b898b69671862196b861a5987382738173769296718741a621862192a0a9409740914061a597a387a392a390a38493a983a2738273a6537653635284715371a341a940984084a787a35273a07375a1a471a371a341) = box27686_12_gram844_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b69671862196b861a5987382738173769296718741a621862192a0a9409740914061a597a387a392a390a38493a983a2738273a6537653635284715371a341a940984084a787a35273a07375a1a471a371a341 box27686_12_gram844_run0_eq (box27686_12_gram844_run32_eq)

def box27686_12_gram844 : Tree 12 := .close 44 0x86b996b898b69671862196b861a5987382738173769296718741a621862192a0a9409740914061a597a387a392a390a38493a983a2738273a6537653635284715371a341a940984084a787a35273a07375a1a471a371a341
private theorem box27686_12_gram844_checked : box27686_12_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram843_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram844_run (by decide +kernel)

private def box27686_12_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram843_right.bind (run row27686Orientation.signs 32 0x816286919671986186b996b898b661a598738273217382a19671a651a6218621762132a09740914061a590a3a2738273217376a2a0515031a62132a0a940984061a587a38493a273a073a653635284715371a051a341984084a7a6755273507387a175a182a1a471))).map Grid.toRows)
private def box27686_12_gram845_run0 : Option (Grid 12) := box27686_12_gram845_run0Rows.map Grid.ofRows
private theorem box27686_12_gram845_run0_eq : (box27686_12_gram843_right.bind (run row27686Orientation.signs 32 0x816286919671986186b996b898b661a598738273217382a19671a651a6218621762132a09740914061a590a3a2738273217376a2a0515031a62132a0a940984061a587a38493a273a073a653635284715371a051a341984084a7a6755273507387a175a182a1a471)) = box27686_12_gram845_run0 := by decide +kernel

private def box27686_12_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram845_run0.bind (run row27686Orientation.signs 20 0x816286919671986186b996b898b661a598738273217382a19671a651a6218621762132a097409140))).map Grid.toRows)
private def box27686_12_gram845_run32 : Option (Grid 12) := box27686_12_gram845_run32Rows.map Grid.ofRows
private theorem box27686_12_gram845_run32_eq : (box27686_12_gram845_run0.bind (run row27686Orientation.signs 20 0x816286919671986186b996b898b661a598738273217382a19671a651a6218621762132a097409140)) = box27686_12_gram845_run32 := by decide +kernel

private theorem box27686_12_gram845_run : box27686_12_gram843_right.bind (run row27686Orientation.signs 52 0x816286919671986186b996b898b661a598738273217382a19671a651a6218621762132a09740914061a590a3a2738273217376a2a0515031a62132a0a940984061a587a38493a273a073a653635284715371a051a341984084a7a6755273507387a175a182a1a471) = box27686_12_gram845_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x816286919671986186b996b898b661a598738273217382a19671a651a6218621762132a09740914061a590a3a2738273217376a2a0515031a62132a0a940984061a587a38493a273a073a653635284715371a051a341984084a7a6755273507387a175a182a1a471 box27686_12_gram845_run0_eq (box27686_12_gram845_run32_eq)

def box27686_12_gram845 : Tree 12 := .close 52 0x816286919671986186b996b898b661a598738273217382a19671a651a6218621762132a09740914061a590a3a2738273217376a2a0515031a62132a0a940984061a587a38493a273a073a653635284715371a051a341984084a7a6755273507387a175a182a1a471
private theorem box27686_12_gram845_checked : box27686_12_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram843_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram845_run (by decide +kernel)

def box27686_12_gram843 : Tree 12 := .split 21 0x849398408493807384a787a321736372a3419731503140313270985395439143a4715471537143717031 1 10 (148025120143701) box27686_12_gram844 box27686_12_gram845
private theorem box27686_12_gram843_checked : box27686_12_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram842_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram843_run box27686_12_gram843_left_eq box27686_12_gram843_right_eq box27686_12_gram844_checked box27686_12_gram845_checked

private def box27686_12_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram842_right.bind (run row27686Orientation.signs 32 0x61a52173507376a25371a621a94032108493a2732173a0519840321061a58493217380735073a65363529840321084a787a375a35273217380736372a34150314031327087a375a3914387a1a471a371537143717031))).map Grid.toRows)
private def box27686_12_gram846_run0 : Option (Grid 12) := box27686_12_gram846_run0Rows.map Grid.ofRows
private theorem box27686_12_gram846_run0_eq : (box27686_12_gram842_right.bind (run row27686Orientation.signs 32 0x61a52173507376a25371a621a94032108493a2732173a0519840321061a58493217380735073a65363529840321084a787a375a35273217380736372a34150314031327087a375a3914387a1a471a371537143717031)) = box27686_12_gram846_run0 := by decide +kernel

private def box27686_12_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram846_run0.bind (run row27686Orientation.signs 11 0x61a52173507376a25371a621a94032108493a2732173))).map Grid.toRows)
private def box27686_12_gram846_run32 : Option (Grid 12) := box27686_12_gram846_run32Rows.map Grid.ofRows
private theorem box27686_12_gram846_run32_eq : (box27686_12_gram846_run0.bind (run row27686Orientation.signs 11 0x61a52173507376a25371a621a94032108493a2732173)) = box27686_12_gram846_run32 := by decide +kernel

private theorem box27686_12_gram846_run : box27686_12_gram842_right.bind (run row27686Orientation.signs 43 0x61a52173507376a25371a621a94032108493a2732173a0519840321061a58493217380735073a65363529840321084a787a375a35273217380736372a34150314031327087a375a3914387a1a471a371537143717031) = box27686_12_gram846_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a52173507376a25371a621a94032108493a2732173a0519840321061a58493217380735073a65363529840321084a787a375a35273217380736372a34150314031327087a375a3914387a1a471a371537143717031 box27686_12_gram846_run0_eq (box27686_12_gram846_run32_eq)

private def box27686_12_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram846_run32 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram846_left : Option (Grid 12) := box27686_12_gram846_leftRows.map Grid.ofRows
private theorem box27686_12_gram846_left_eq : splitChild? row27686Orientation.signs box27686_12_gram846_run32 0 0 1 10 (148025120143701) false = box27686_12_gram846_left := by decide +kernel

private def box27686_12_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram846_run32 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram846_right : Option (Grid 12) := box27686_12_gram846_rightRows.map Grid.ofRows
private theorem box27686_12_gram846_right_eq : splitChild? row27686Orientation.signs box27686_12_gram846_run32 0 0 1 10 (148025120143701) true = box27686_12_gram846_right := by decide +kernel

private def box27686_12_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram846_left.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b6967197418621762198409740914086b961a590a38493a983827321738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a2738273a0738073507387a175a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_12_gram847_run0 : Option (Grid 12) := box27686_12_gram847_run0Rows.map Grid.ofRows
private theorem box27686_12_gram847_run0_eq : (box27686_12_gram846_left.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b6967197418621762198409740914086b961a590a38493a983827321738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a2738273a0738073507387a175a1a471a371a051a341a621)) = box27686_12_gram847_run0 := by decide +kernel

private def box27686_12_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram847_run0.bind (run row27686Orientation.signs 20 0x86919681986186b996b898b6967197418621762198409740914086b961a590a38493a98382732173))).map Grid.toRows)
private def box27686_12_gram847_run32 : Option (Grid 12) := box27686_12_gram847_run32Rows.map Grid.ofRows
private theorem box27686_12_gram847_run32_eq : (box27686_12_gram847_run0.bind (run row27686Orientation.signs 20 0x86919681986186b996b898b6967197418621762198409740914086b961a590a38493a98382732173)) = box27686_12_gram847_run32 := by decide +kernel

private theorem box27686_12_gram847_run : box27686_12_gram846_left.bind (run row27686Orientation.signs 52 0x86919681986186b996b898b6967197418621762198409740914086b961a590a38493a983827321738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a2738273a0738073507387a175a1a471a371a051a341a621) = box27686_12_gram847_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86919681986186b996b898b6967197418621762198409740914086b961a590a38493a983827321738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a2738273a0738073507387a175a1a471a371a051a341a621 box27686_12_gram847_run0_eq (box27686_12_gram847_run32_eq)

def box27686_12_gram847 : Tree 12 := .close 52 0x86919681986186b996b898b6967197418621762198409740914086b961a590a38493a983827321738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a2738273a0738073507387a175a1a471a371a051a341a621
private theorem box27686_12_gram847_checked : box27686_12_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram846_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram847_run (by decide +kernel)

private def box27686_12_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram846_right.bind (run row27686Orientation.signs 32 0x96b898b6967197418621762198409740914086b998b661a590a38493827321738073914382a196718471a651a0519741a34197314031a6218621762132a0a9409840914084a743a761a5a67587a390a3a27382732173a0738073507387a175a182a1a471a051a341a6213210))).map Grid.toRows)
private def box27686_12_gram848_run0 : Option (Grid 12) := box27686_12_gram848_run0Rows.map Grid.ofRows
private theorem box27686_12_gram848_run0_eq : (box27686_12_gram846_right.bind (run row27686Orientation.signs 32 0x96b898b6967197418621762198409740914086b998b661a590a38493827321738073914382a196718471a651a0519741a34197314031a6218621762132a0a9409840914084a743a761a5a67587a390a3a27382732173a0738073507387a175a182a1a471a051a341a6213210)) = box27686_12_gram848_run0 := by decide +kernel

private def box27686_12_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram848_run0.bind (run row27686Orientation.signs 22 0x96b898b6967197418621762198409740914086b998b661a590a38493827321738073914382a196718471a651))).map Grid.toRows)
private def box27686_12_gram848_run32 : Option (Grid 12) := box27686_12_gram848_run32Rows.map Grid.ofRows
private theorem box27686_12_gram848_run32_eq : (box27686_12_gram848_run0.bind (run row27686Orientation.signs 22 0x96b898b6967197418621762198409740914086b998b661a590a38493827321738073914382a196718471a651)) = box27686_12_gram848_run32 := by decide +kernel

private theorem box27686_12_gram848_run : box27686_12_gram846_right.bind (run row27686Orientation.signs 54 0x96b898b6967197418621762198409740914086b998b661a590a38493827321738073914382a196718471a651a0519741a34197314031a6218621762132a0a9409840914084a743a761a5a67587a390a3a27382732173a0738073507387a175a182a1a471a051a341a6213210) = box27686_12_gram848_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x96b898b6967197418621762198409740914086b998b661a590a38493827321738073914382a196718471a651a0519741a34197314031a6218621762132a0a9409840914084a743a761a5a67587a390a3a27382732173a0738073507387a175a182a1a471a051a341a6213210 box27686_12_gram848_run0_eq (box27686_12_gram848_run32_eq)

def box27686_12_gram848 : Tree 12 := .close 54 0x96b898b6967197418621762198409740914086b998b661a590a38493827321738073914382a196718471a651a0519741a34197314031a6218621762132a0a9409840914084a743a761a5a67587a390a3a27382732173a0738073507387a175a182a1a471a051a341a6213210
private theorem box27686_12_gram848_checked : box27686_12_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram846_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram848_run (by decide +kernel)

def box27686_12_gram846 : Tree 12 := .split 43 0x61a52173507376a25371a621a94032108493a2732173a0519840321061a58493217380735073a65363529840321084a787a375a35273217380736372a34150314031327087a375a3914387a1a471a371537143717031 1 10 (148025120143701) box27686_12_gram847 box27686_12_gram848
private theorem box27686_12_gram846_checked : box27686_12_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram842_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram846_run box27686_12_gram846_left_eq box27686_12_gram846_right_eq box27686_12_gram847_checked box27686_12_gram848_checked

def box27686_12_gram842 : Tree 12 := .split 0 0x0 1 7 (-78228204475853) box27686_12_gram843 box27686_12_gram846
private theorem box27686_12_gram842_checked : box27686_12_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram841_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram842_run box27686_12_gram842_left_eq box27686_12_gram842_right_eq box27686_12_gram843_checked box27686_12_gram846_checked

private def box27686_12_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram841_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_12_gram849_run0 : Option (Grid 12) := box27686_12_gram849_run0Rows.map Grid.ofRows
private theorem box27686_12_gram849_run0_eq : (box27686_12_gram841_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_12_gram849_run0 := by decide +kernel

private theorem box27686_12_gram849_run : box27686_12_gram841_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_12_gram849_run0 :=
  box27686_12_gram849_run0_eq

private def box27686_12_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram849_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram849_left : Option (Grid 12) := box27686_12_gram849_leftRows.map Grid.ofRows
private theorem box27686_12_gram849_left_eq : splitChild? row27686Orientation.signs box27686_12_gram849_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram849_left := by decide +kernel

private def box27686_12_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram849_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram849_right : Option (Grid 12) := box27686_12_gram849_rightRows.map Grid.ofRows
private theorem box27686_12_gram849_right_eq : splitChild? row27686Orientation.signs box27686_12_gram849_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram849_right := by decide +kernel

private def box27686_12_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram849_left.bind (run row27686Orientation.signs 29 0x879384939840847184a787938493a9409840974084a787a384932173a07363725371a341973140313270981080735073914375a1a47143717031))).map Grid.toRows)
private def box27686_12_gram850_run0 : Option (Grid 12) := box27686_12_gram850_run0Rows.map Grid.ofRows
private theorem box27686_12_gram850_run0_eq : (box27686_12_gram849_left.bind (run row27686Orientation.signs 29 0x879384939840847184a787938493a9409840974084a787a384932173a07363725371a341973140313270981080735073914375a1a47143717031)) = box27686_12_gram850_run0 := by decide +kernel

private theorem box27686_12_gram850_run : box27686_12_gram849_left.bind (run row27686Orientation.signs 29 0x879384939840847184a787938493a9409840974084a787a384932173a07363725371a341973140313270981080735073914375a1a47143717031) = box27686_12_gram850_run0 :=
  box27686_12_gram850_run0_eq

private def box27686_12_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram850_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram850_left : Option (Grid 12) := box27686_12_gram850_leftRows.map Grid.ofRows
private theorem box27686_12_gram850_left_eq : splitChild? row27686Orientation.signs box27686_12_gram850_run0 0 0 1 10 (148025120143701) false = box27686_12_gram850_left := by decide +kernel

private def box27686_12_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram850_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram850_right : Option (Grid 12) := box27686_12_gram850_rightRows.map Grid.ofRows
private theorem box27686_12_gram850_right_eq : splitChild? row27686Orientation.signs box27686_12_gram850_run0 0 0 1 10 (148025120143701) true = box27686_12_gram850_right := by decide +kernel

private def box27686_12_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram850_left.bind (run row27686Orientation.signs 32 0xa953a3829562965296719571826192a0a94086b996b895b652b661a59174b2a397839873b5738173b7929671a05187415031a621862192a0a9409740b3a9b39861a5b794917497a387a392a382a390a38193a9839873a2738273a65376929672635253718741a34192a0a9409740914084a797a387a392a390a3a983a2735273a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_12_gram851_run0 : Option (Grid 12) := box27686_12_gram851_run0Rows.map Grid.ofRows
private theorem box27686_12_gram851_run0_eq : (box27686_12_gram850_left.bind (run row27686Orientation.signs 32 0xa953a3829562965296719571826192a0a94086b996b895b652b661a59174b2a397839873b5738173b7929671a05187415031a621862192a0a9409740b3a9b39861a5b794917497a387a392a382a390a38193a9839873a2738273a65376929672635253718741a34192a0a9409740914084a797a387a392a390a3a983a2735273a07375a1a471a371a051a341)) = box27686_12_gram851_run0 := by decide +kernel

private def box27686_12_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram851_run0.bind (run row27686Orientation.signs 32 0xa953a3829562965296719571826192a0a94086b996b895b652b661a59174b2a397839873b5738173b7929671a05187415031a621862192a0a9409740b3a9b39861a5b794917497a387a392a3))).map Grid.toRows)
private def box27686_12_gram851_run32 : Option (Grid 12) := box27686_12_gram851_run32Rows.map Grid.ofRows
private theorem box27686_12_gram851_run32_eq : (box27686_12_gram851_run0.bind (run row27686Orientation.signs 32 0xa953a3829562965296719571826192a0a94086b996b895b652b661a59174b2a397839873b5738173b7929671a05187415031a621862192a0a9409740b3a9b39861a5b794917497a387a392a3)) = box27686_12_gram851_run32 := by decide +kernel

private def box27686_12_gram851_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram851_run32.bind (run row27686Orientation.signs 6 0xa953a3829562965296719571))).map Grid.toRows)
private def box27686_12_gram851_run64 : Option (Grid 12) := box27686_12_gram851_run64Rows.map Grid.ofRows
private theorem box27686_12_gram851_run64_eq : (box27686_12_gram851_run32.bind (run row27686Orientation.signs 6 0xa953a3829562965296719571)) = box27686_12_gram851_run64 := by decide +kernel

private theorem box27686_12_gram851_run : box27686_12_gram850_left.bind (run row27686Orientation.signs 70 0xa953a3829562965296719571826192a0a94086b996b895b652b661a59174b2a397839873b5738173b7929671a05187415031a621862192a0a9409740b3a9b39861a5b794917497a387a392a382a390a38193a9839873a2738273a65376929672635253718741a34192a0a9409740914084a797a387a392a390a3a983a2735273a07375a1a471a371a051a341) = box27686_12_gram851_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xa953a3829562965296719571826192a0a94086b996b895b652b661a59174b2a397839873b5738173b7929671a05187415031a621862192a0a9409740b3a9b39861a5b794917497a387a392a382a390a38193a9839873a2738273a65376929672635253718741a34192a0a9409740914084a797a387a392a390a3a983a2735273a07375a1a471a371a051a341 box27686_12_gram851_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xa953a3829562965296719571826192a0a94086b996b895b652b661a59174b2a397839873b5738173b7929671a05187415031a621862192a0a9409740b3a9b39861a5b794917497a387a392a3 box27686_12_gram851_run32_eq (box27686_12_gram851_run64_eq))

def box27686_12_gram851 : Tree 12 := .close 70 0xa953a3829562965296719571826192a0a94086b996b895b652b661a59174b2a397839873b5738173b7929671a05187415031a621862192a0a9409740b3a9b39861a5b794917497a387a392a382a390a38193a9839873a2738273a65376929672635253718741a34192a0a9409740914084a797a387a392a390a3a983a2735273a07375a1a471a371a051a341
private theorem box27686_12_gram851_checked : box27686_12_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram850_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram851_run (by decide +kernel)

private def box27686_12_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram850_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a693a073a3826372607295627691967195718261a65192a032a0a940974086b996b898b661a592a390a398739671a651a62186217621a9409740914061a582a390a3a273827352732173914376a2a051a34150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram852_run0 : Option (Grid 12) := box27686_12_gram852_run0Rows.map Grid.ofRows
private theorem box27686_12_gram852_run0_eq : (box27686_12_gram850_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a693a073a3826372607295627691967195718261a65192a032a0a940974086b996b898b661a592a390a398739671a651a62186217621a9409740914061a582a390a3a273827352732173914376a2a051a34150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341)) = box27686_12_gram852_run0 := by decide +kernel

private def box27686_12_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram852_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a693a073a3826372607295627691967195718261a65192a032a0a940974086b996b898b661a592a390a398739671a651a62186217621a9409740914061a582a390a3a2738273))).map Grid.toRows)
private def box27686_12_gram852_run32 : Option (Grid 12) := box27686_12_gram852_run32Rows.map Grid.ofRows
private theorem box27686_12_gram852_run32_eq : (box27686_12_gram852_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a693a073a3826372607295627691967195718261a65192a032a0a940974086b996b898b661a592a390a398739671a651a62186217621a9409740914061a582a390a3a2738273)) = box27686_12_gram852_run32 := by decide +kernel

private def box27686_12_gram852_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram852_run32.bind (run row27686Orientation.signs 8 0xa09696a5a695a96590a3a693a073a382))).map Grid.toRows)
private def box27686_12_gram852_run64 : Option (Grid 12) := box27686_12_gram852_run64Rows.map Grid.ofRows
private theorem box27686_12_gram852_run64_eq : (box27686_12_gram852_run32.bind (run row27686Orientation.signs 8 0xa09696a5a695a96590a3a693a073a382)) = box27686_12_gram852_run64 := by decide +kernel

private theorem box27686_12_gram852_run : box27686_12_gram850_right.bind (run row27686Orientation.signs 72 0xa09696a5a695a96590a3a693a073a3826372607295627691967195718261a65192a032a0a940974086b996b898b661a592a390a398739671a651a62186217621a9409740914061a582a390a3a273827352732173914376a2a051a34150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341) = box27686_12_gram852_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa09696a5a695a96590a3a693a073a3826372607295627691967195718261a65192a032a0a940974086b996b898b661a592a390a398739671a651a62186217621a9409740914061a582a390a3a273827352732173914376a2a051a34150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341 box27686_12_gram852_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa09696a5a695a96590a3a693a073a3826372607295627691967195718261a65192a032a0a940974086b996b898b661a592a390a398739671a651a62186217621a9409740914061a582a390a3a2738273 box27686_12_gram852_run32_eq (box27686_12_gram852_run64_eq))

def box27686_12_gram852 : Tree 12 := .close 72 0xa09696a5a695a96590a3a693a073a3826372607295627691967195718261a65192a032a0a940974086b996b898b661a592a390a398739671a651a62186217621a9409740914061a582a390a3a273827352732173914376a2a051a34150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341
private theorem box27686_12_gram852_checked : box27686_12_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram850_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram852_run (by decide +kernel)

def box27686_12_gram850 : Tree 12 := .split 29 0x879384939840847184a787938493a9409840974084a787a384932173a07363725371a341973140313270981080735073914375a1a47143717031 1 10 (148025120143701) box27686_12_gram851 box27686_12_gram852
private theorem box27686_12_gram850_checked : box27686_12_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram849_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram850_run box27686_12_gram850_left_eq box27686_12_gram850_right_eq box27686_12_gram851_checked box27686_12_gram852_checked

private def box27686_12_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram849_right.bind (run row27686Orientation.signs 32 0x762161a576a2a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a3419731503140313270914387a175a1a471537143717031))).map Grid.toRows)
private def box27686_12_gram853_run0 : Option (Grid 12) := box27686_12_gram853_run0Rows.map Grid.ofRows
private theorem box27686_12_gram853_run0_eq : (box27686_12_gram849_right.bind (run row27686Orientation.signs 32 0x762161a576a2a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a3419731503140313270914387a175a1a471537143717031)) = box27686_12_gram853_run0 := by decide +kernel

private def box27686_12_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram853_run0.bind (run row27686Orientation.signs 4 0x762161a576a2a621))).map Grid.toRows)
private def box27686_12_gram853_run32 : Option (Grid 12) := box27686_12_gram853_run32Rows.map Grid.ofRows
private theorem box27686_12_gram853_run32_eq : (box27686_12_gram853_run0.bind (run row27686Orientation.signs 4 0x762161a576a2a621)) = box27686_12_gram853_run32 := by decide +kernel

private theorem box27686_12_gram853_run : box27686_12_gram849_right.bind (run row27686Orientation.signs 36 0x762161a576a2a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a3419731503140313270914387a175a1a471537143717031) = box27686_12_gram853_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x762161a576a2a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a3419731503140313270914387a175a1a471537143717031 box27686_12_gram853_run0_eq (box27686_12_gram853_run32_eq)

private def box27686_12_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram853_run32 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram853_left : Option (Grid 12) := box27686_12_gram853_leftRows.map Grid.ofRows
private theorem box27686_12_gram853_left_eq : splitChild? row27686Orientation.signs box27686_12_gram853_run32 0 0 1 10 (148025120143701) false = box27686_12_gram853_left := by decide +kernel

private def box27686_12_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram853_run32 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram853_right : Option (Grid 12) := box27686_12_gram853_rightRows.map Grid.ofRows
private theorem box27686_12_gram853_right_eq : splitChild? row27686Orientation.signs box27686_12_gram853_run32 0 0 1 10 (148025120143701) true = box27686_12_gram853_right := by decide +kernel

private def box27686_12_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram853_left.bind (run row27686Orientation.signs 32 0x218682a3a27381732173a38287328261862132a086b961a59873a273827381732173a0739671a62132a098409740914084a761a587a390a380a3a983a27387a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_12_gram854_run0 : Option (Grid 12) := box27686_12_gram854_run0Rows.map Grid.ofRows
private theorem box27686_12_gram854_run0_eq : (box27686_12_gram853_left.bind (run row27686Orientation.signs 32 0x218682a3a27381732173a38287328261862132a086b961a59873a273827381732173a0739671a62132a098409740914084a761a587a390a380a3a983a27387a1a471a371a051a341a621)) = box27686_12_gram854_run0 := by decide +kernel

private def box27686_12_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram854_run0.bind (run row27686Orientation.signs 5 0x218682a3a27381732173))).map Grid.toRows)
private def box27686_12_gram854_run32 : Option (Grid 12) := box27686_12_gram854_run32Rows.map Grid.ofRows
private theorem box27686_12_gram854_run32_eq : (box27686_12_gram854_run0.bind (run row27686Orientation.signs 5 0x218682a3a27381732173)) = box27686_12_gram854_run32 := by decide +kernel

private theorem box27686_12_gram854_run : box27686_12_gram853_left.bind (run row27686Orientation.signs 37 0x218682a3a27381732173a38287328261862132a086b961a59873a273827381732173a0739671a62132a098409740914084a761a587a390a380a3a983a27387a1a471a371a051a341a621) = box27686_12_gram854_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x218682a3a27381732173a38287328261862132a086b961a59873a273827381732173a0739671a62132a098409740914084a761a587a390a380a3a983a27387a1a471a371a051a341a621 box27686_12_gram854_run0_eq (box27686_12_gram854_run32_eq)

def box27686_12_gram854 : Tree 12 := .close 37 0x218682a3a27381732173a38287328261862132a086b961a59873a273827381732173a0739671a62132a098409740914084a761a587a390a380a3a983a27387a1a471a371a051a341a621
private theorem box27686_12_gram854_checked : box27686_12_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram853_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram854_run (by decide +kernel)

private def box27686_12_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram853_right.bind (run row27686Orientation.signs 32 0x96b898b69873967197318621762198409740914086b961a58493827321738073914396718471a6514031a62132a09840974084a743a761a587a390a3a273a073a471a051a341))).map Grid.toRows)
private def box27686_12_gram855_run0 : Option (Grid 12) := box27686_12_gram855_run0Rows.map Grid.ofRows
private theorem box27686_12_gram855_run0_eq : (box27686_12_gram853_right.bind (run row27686Orientation.signs 32 0x96b898b69873967197318621762198409740914086b961a58493827321738073914396718471a6514031a62132a09840974084a743a761a587a390a3a273a073a471a051a341)) = box27686_12_gram855_run0 := by decide +kernel

private def box27686_12_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram855_run0.bind (run row27686Orientation.signs 3 0x96b898b69873))).map Grid.toRows)
private def box27686_12_gram855_run32 : Option (Grid 12) := box27686_12_gram855_run32Rows.map Grid.ofRows
private theorem box27686_12_gram855_run32_eq : (box27686_12_gram855_run0.bind (run row27686Orientation.signs 3 0x96b898b69873)) = box27686_12_gram855_run32 := by decide +kernel

private theorem box27686_12_gram855_run : box27686_12_gram853_right.bind (run row27686Orientation.signs 35 0x96b898b69873967197318621762198409740914086b961a58493827321738073914396718471a6514031a62132a09840974084a743a761a587a390a3a273a073a471a051a341) = box27686_12_gram855_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x96b898b69873967197318621762198409740914086b961a58493827321738073914396718471a6514031a62132a09840974084a743a761a587a390a3a273a073a471a051a341 box27686_12_gram855_run0_eq (box27686_12_gram855_run32_eq)

def box27686_12_gram855 : Tree 12 := .close 35 0x96b898b69873967197318621762198409740914086b961a58493827321738073914396718471a6514031a62132a09840974084a743a761a587a390a3a273a073a471a051a341
private theorem box27686_12_gram855_checked : box27686_12_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram853_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram855_run (by decide +kernel)

def box27686_12_gram853 : Tree 12 := .split 36 0x762161a576a2a62161a5a62161a58493a621984061a58493a6536352a940984084a7a27352732173a073807350736372a3419731503140313270914387a175a1a471537143717031 1 10 (148025120143701) box27686_12_gram854 box27686_12_gram855
private theorem box27686_12_gram853_checked : box27686_12_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram849_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram853_run box27686_12_gram853_left_eq box27686_12_gram853_right_eq box27686_12_gram854_checked box27686_12_gram855_checked

def box27686_12_gram849 : Tree 12 := .split 1 0x87a3 1 7 (-78228204475853) box27686_12_gram850 box27686_12_gram853
private theorem box27686_12_gram849_checked : box27686_12_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram841_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram849_run box27686_12_gram849_left_eq box27686_12_gram849_right_eq box27686_12_gram850_checked box27686_12_gram853_checked

def box27686_12_gram841 : Tree 12 := .split 3 0x75a1a941a341 3 7 (26281139228100) box27686_12_gram842 box27686_12_gram849
theorem box27686_12_gram841_checked : box27686_12_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram831_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram841_run box27686_12_gram841_left_eq box27686_12_gram841_right_eq box27686_12_gram842_checked box27686_12_gram849_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
