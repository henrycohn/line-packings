module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram913_right.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
private def box27686_18_gram923_run0 : Option (Grid 12) := box27686_18_gram923_run0Rows.map Grid.ofRows
private theorem box27686_18_gram923_run0_eq : (box27686_18_gram913_right.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_18_gram923_run0 := by decide +kernel

private theorem box27686_18_gram923_run : box27686_18_gram913_right.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_18_gram923_run0 :=
  box27686_18_gram923_run0_eq

private def box27686_18_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram923_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram923_left : Option (Grid 12) := box27686_18_gram923_leftRows.map Grid.ofRows
private theorem box27686_18_gram923_left_eq : splitChild? row27686Orientation.signs box27686_18_gram923_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram923_left := by decide +kernel

private def box27686_18_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram923_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram923_right : Option (Grid 12) := box27686_18_gram923_rightRows.map Grid.ofRows
private theorem box27686_18_gram923_right_eq : splitChild? row27686Orientation.signs box27686_18_gram923_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram923_right := by decide +kernel

private def box27686_18_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram923_left.bind (run row27686Orientation.signs 20 0x98408493819384a098408493403184a098409143437184a743a7a0738073a07287a1a471a3717031))).map Grid.toRows)
private def box27686_18_gram924_run0 : Option (Grid 12) := box27686_18_gram924_run0Rows.map Grid.ofRows
private theorem box27686_18_gram924_run0_eq : (box27686_18_gram923_left.bind (run row27686Orientation.signs 20 0x98408493819384a098408493403184a098409143437184a743a7a0738073a07287a1a471a3717031)) = box27686_18_gram924_run0 := by decide +kernel

private theorem box27686_18_gram924_run : box27686_18_gram923_left.bind (run row27686Orientation.signs 20 0x98408493819384a098408493403184a098409143437184a743a7a0738073a07287a1a471a3717031) = box27686_18_gram924_run0 :=
  box27686_18_gram924_run0_eq

private def box27686_18_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram924_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram924_left : Option (Grid 12) := box27686_18_gram924_leftRows.map Grid.ofRows
private theorem box27686_18_gram924_left_eq : splitChild? row27686Orientation.signs box27686_18_gram924_run0 0 0 1 10 (103808708221115) false = box27686_18_gram924_left := by decide +kernel

private def box27686_18_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram924_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram924_right : Option (Grid 12) := box27686_18_gram924_rightRows.map Grid.ofRows
private theorem box27686_18_gram924_right_eq : splitChild? row27686Orientation.signs box27686_18_gram924_run0 0 0 1 10 (103808708221115) true = box27686_18_gram924_right := by decide +kernel

private def box27686_18_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram924_left.bind (run row27686Orientation.signs 32 0xb59781939173b781957195419731b198b1849174978387a184909840819391738471b19791749783807387a1b781b1848193b183917397318490b3989174b7939783807387a19840b398819391738471984091749783807387a184715341819354719174978387a175a184a1a471))).map Grid.toRows)
private def box27686_18_gram925_run0 : Option (Grid 12) := box27686_18_gram925_run0Rows.map Grid.ofRows
private theorem box27686_18_gram925_run0_eq : (box27686_18_gram924_left.bind (run row27686Orientation.signs 32 0xb59781939173b781957195419731b198b1849174978387a184909840819391738471b19791749783807387a1b781b1848193b183917397318490b3989174b7939783807387a19840b398819391738471984091749783807387a184715341819354719174978387a175a184a1a471)) = box27686_18_gram925_run0 := by decide +kernel

private def box27686_18_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram925_run0.bind (run row27686Orientation.signs 23 0xb59781939173b781957195419731b198b1849174978387a184909840819391738471b19791749783807387a1b781))).map Grid.toRows)
private def box27686_18_gram925_run32 : Option (Grid 12) := box27686_18_gram925_run32Rows.map Grid.ofRows
private theorem box27686_18_gram925_run32_eq : (box27686_18_gram925_run0.bind (run row27686Orientation.signs 23 0xb59781939173b781957195419731b198b1849174978387a184909840819391738471b19791749783807387a1b781)) = box27686_18_gram925_run32 := by decide +kernel

private theorem box27686_18_gram925_run : box27686_18_gram924_left.bind (run row27686Orientation.signs 55 0xb59781939173b781957195419731b198b1849174978387a184909840819391738471b19791749783807387a1b781b1848193b183917397318490b3989174b7939783807387a19840b398819391738471984091749783807387a184715341819354719174978387a175a184a1a471) = box27686_18_gram925_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb59781939173b781957195419731b198b1849174978387a184909840819391738471b19791749783807387a1b781b1848193b183917397318490b3989174b7939783807387a19840b398819391738471984091749783807387a184715341819354719174978387a175a184a1a471 box27686_18_gram925_run0_eq (box27686_18_gram925_run32_eq)

private def box27686_18_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram925_run32 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram925_left : Option (Grid 12) := box27686_18_gram925_leftRows.map Grid.ofRows
private theorem box27686_18_gram925_left_eq : splitChild? row27686Orientation.signs box27686_18_gram925_run32 0 0 3 7 (82254508546925) false = box27686_18_gram925_left := by decide +kernel

private def box27686_18_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram925_run32 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram925_right : Option (Grid 12) := box27686_18_gram925_rightRows.map Grid.ofRows
private theorem box27686_18_gram925_right_eq : splitChild? row27686Orientation.signs box27686_18_gram925_run32 0 0 3 7 (82254508546925) true = box27686_18_gram925_right := by decide +kernel

private def box27686_18_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram925_left.bind (run row27686Orientation.signs 31 0x70627681608186b996b896a586a561a5a9748193a653635295718571954197313270984063209174a983978385735273607287a1a3715371903170313270))).map Grid.toRows)
private def box27686_18_gram926_run0 : Option (Grid 12) := box27686_18_gram926_run0Rows.map Grid.ofRows
private theorem box27686_18_gram926_run0_eq : (box27686_18_gram925_left.bind (run row27686Orientation.signs 31 0x70627681608186b996b896a586a561a5a9748193a653635295718571954197313270984063209174a983978385735273607287a1a3715371903170313270)) = box27686_18_gram926_run0 := by decide +kernel

private theorem box27686_18_gram926_run : box27686_18_gram925_left.bind (run row27686Orientation.signs 31 0x70627681608186b996b896a586a561a5a9748193a653635295718571954197313270984063209174a983978385735273607287a1a3715371903170313270) = box27686_18_gram926_run0 :=
  box27686_18_gram926_run0_eq

def box27686_18_gram926 : Tree 12 := .close 31 0x70627681608186b996b896a586a561a5a9748193a653635295718571954197313270984063209174a983978385735273607287a1a3715371903170313270
private theorem box27686_18_gram926_checked : box27686_18_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram925_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram926_run (by decide +kernel)

private def box27686_18_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram925_right.bind (run row27686Orientation.signs 32 0xb265b273b753b792b562b281973192a0b398b597b297b197b265917481939783a27382735273917381732173b79287a1b7819571954153419731903192a032709840b597b197b265a97491748193a98397839573a273527391738173a0738073a07287a1b7818471a3715371437195419731903170313270))).map Grid.toRows)
private def box27686_18_gram927_run0 : Option (Grid 12) := box27686_18_gram927_run0Rows.map Grid.ofRows
private theorem box27686_18_gram927_run0_eq : (box27686_18_gram925_right.bind (run row27686Orientation.signs 32 0xb265b273b753b792b562b281973192a0b398b597b297b197b265917481939783a27382735273917381732173b79287a1b7819571954153419731903192a032709840b597b197b265a97491748193a98397839573a273527391738173a0738073a07287a1b7818471a3715371437195419731903170313270)) = box27686_18_gram927_run0 := by decide +kernel

private def box27686_18_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram927_run0.bind (run row27686Orientation.signs 28 0xb265b273b753b792b562b281973192a0b398b597b297b197b265917481939783a27382735273917381732173b79287a1b781957195415341))).map Grid.toRows)
private def box27686_18_gram927_run32 : Option (Grid 12) := box27686_18_gram927_run32Rows.map Grid.ofRows
private theorem box27686_18_gram927_run32_eq : (box27686_18_gram927_run0.bind (run row27686Orientation.signs 28 0xb265b273b753b792b562b281973192a0b398b597b297b197b265917481939783a27382735273917381732173b79287a1b781957195415341)) = box27686_18_gram927_run32 := by decide +kernel

private theorem box27686_18_gram927_run : box27686_18_gram925_right.bind (run row27686Orientation.signs 60 0xb265b273b753b792b562b281973192a0b398b597b297b197b265917481939783a27382735273917381732173b79287a1b7819571954153419731903192a032709840b597b197b265a97491748193a98397839573a273527391738173a0738073a07287a1b7818471a3715371437195419731903170313270) = box27686_18_gram927_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb265b273b753b792b562b281973192a0b398b597b297b197b265917481939783a27382735273917381732173b79287a1b7819571954153419731903192a032709840b597b197b265a97491748193a98397839573a273527391738173a0738073a07287a1b7818471a3715371437195419731903170313270 box27686_18_gram927_run0_eq (box27686_18_gram927_run32_eq)

def box27686_18_gram927 : Tree 12 := .close 60 0xb265b273b753b792b562b281973192a0b398b597b297b197b265917481939783a27382735273917381732173b79287a1b7819571954153419731903192a032709840b597b197b265a97491748193a98397839573a273527391738173a0738073a07287a1b7818471a3715371437195419731903170313270
private theorem box27686_18_gram927_checked : box27686_18_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram925_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram927_run (by decide +kernel)

def box27686_18_gram925 : Tree 12 := .split 55 0xb59781939173b781957195419731b198b1849174978387a184909840819391738471b19791749783807387a1b781b1848193b183917397318490b3989174b7939783807387a19840b398819391738471984091749783807387a184715341819354719174978387a175a184a1a471 3 7 (82254508546925) box27686_18_gram926 box27686_18_gram927
private theorem box27686_18_gram925_checked : box27686_18_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram924_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram925_run box27686_18_gram925_left_eq box27686_18_gram925_right_eq box27686_18_gram926_checked box27686_18_gram927_checked

private def box27686_18_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram924_right.bind (run row27686Orientation.signs 5 0x547143a787a175a1a471))).map Grid.toRows)
private def box27686_18_gram928_run0 : Option (Grid 12) := box27686_18_gram928_run0Rows.map Grid.ofRows
private theorem box27686_18_gram928_run0_eq : (box27686_18_gram924_right.bind (run row27686Orientation.signs 5 0x547143a787a175a1a471)) = box27686_18_gram928_run0 := by decide +kernel

private theorem box27686_18_gram928_run : box27686_18_gram924_right.bind (run row27686Orientation.signs 5 0x547143a787a175a1a471) = box27686_18_gram928_run0 :=
  box27686_18_gram928_run0_eq

private def box27686_18_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram928_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram928_left : Option (Grid 12) := box27686_18_gram928_leftRows.map Grid.ofRows
private theorem box27686_18_gram928_left_eq : splitChild? row27686Orientation.signs box27686_18_gram928_run0 0 0 3 7 (82254508546925) false = box27686_18_gram928_left := by decide +kernel

private def box27686_18_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram928_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram928_right : Option (Grid 12) := box27686_18_gram928_rightRows.map Grid.ofRows
private theorem box27686_18_gram928_right_eq : splitChild? row27686Orientation.signs box27686_18_gram928_run0 0 0 3 7 (82254508546925) true = box27686_18_gram928_right := by decide +kernel

private def box27686_18_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram928_left.bind (run row27686Orientation.signs 32 0x826186b996b88675617585738273967186717621984061a59783217380739753a65376539143635287a184719541403184a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram929_run0 : Option (Grid 12) := box27686_18_gram929_run0Rows.map Grid.ofRows
private theorem box27686_18_gram929_run0_eq : (box27686_18_gram928_left.bind (run row27686Orientation.signs 32 0x826186b996b88675617585738273967186717621984061a59783217380739753a65376539143635287a184719541403184a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270)) = box27686_18_gram929_run0 := by decide +kernel

private def box27686_18_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram929_run0.bind (run row27686Orientation.signs 10 0x826186b996b88675617585738273967186717621))).map Grid.toRows)
private def box27686_18_gram929_run32 : Option (Grid 12) := box27686_18_gram929_run32Rows.map Grid.ofRows
private theorem box27686_18_gram929_run32_eq : (box27686_18_gram929_run0.bind (run row27686Orientation.signs 10 0x826186b996b88675617585738273967186717621)) = box27686_18_gram929_run32 := by decide +kernel

private theorem box27686_18_gram929_run : box27686_18_gram928_left.bind (run row27686Orientation.signs 42 0x826186b996b88675617585738273967186717621984061a59783217380739753a65376539143635287a184719541403184a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270) = box27686_18_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b88675617585738273967186717621984061a59783217380739753a65376539143635287a184719541403184a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270 box27686_18_gram929_run0_eq (box27686_18_gram929_run32_eq)

def box27686_18_gram929 : Tree 12 := .close 42 0x826186b996b88675617585738273967186717621984061a59783217380739753a65376539143635287a184719541403184a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270
private theorem box27686_18_gram929_checked : box27686_18_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram928_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram929_run (by decide +kernel)

private def box27686_18_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram928_right.bind (run row27686Orientation.signs 32 0x409898b6967596718671957184717621984096b861a59783807387a19541a6218621984061a584938193a273827321738073a65376539143635287a1403184a03270632043a781935273a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_18_gram930_run0 : Option (Grid 12) := box27686_18_gram930_run0Rows.map Grid.ofRows
private theorem box27686_18_gram930_run0_eq : (box27686_18_gram928_right.bind (run row27686Orientation.signs 32 0x409898b6967596718671957184717621984096b861a59783807387a19541a6218621984061a584938193a273827321738073a65376539143635287a1403184a03270632043a781935273a0738073a0726072a371537170313270)) = box27686_18_gram930_run0 := by decide +kernel

private def box27686_18_gram930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram930_run0.bind (run row27686Orientation.signs 13 0x409898b6967596718671957184717621984096b861a597838073))).map Grid.toRows)
private def box27686_18_gram930_run32 : Option (Grid 12) := box27686_18_gram930_run32Rows.map Grid.ofRows
private theorem box27686_18_gram930_run32_eq : (box27686_18_gram930_run0.bind (run row27686Orientation.signs 13 0x409898b6967596718671957184717621984096b861a597838073)) = box27686_18_gram930_run32 := by decide +kernel

private theorem box27686_18_gram930_run : box27686_18_gram928_right.bind (run row27686Orientation.signs 45 0x409898b6967596718671957184717621984096b861a59783807387a19541a6218621984061a584938193a273827321738073a65376539143635287a1403184a03270632043a781935273a0738073a0726072a371537170313270) = box27686_18_gram930_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b6967596718671957184717621984096b861a59783807387a19541a6218621984061a584938193a273827321738073a65376539143635287a1403184a03270632043a781935273a0738073a0726072a371537170313270 box27686_18_gram930_run0_eq (box27686_18_gram930_run32_eq)

def box27686_18_gram930 : Tree 12 := .close 45 0x409898b6967596718671957184717621984096b861a59783807387a19541a6218621984061a584938193a273827321738073a65376539143635287a1403184a03270632043a781935273a0738073a0726072a371537170313270
private theorem box27686_18_gram930_checked : box27686_18_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram928_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram930_run (by decide +kernel)

def box27686_18_gram928 : Tree 12 := .split 5 0x547143a787a175a1a471 3 7 (82254508546925) box27686_18_gram929 box27686_18_gram930
private theorem box27686_18_gram928_checked : box27686_18_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram924_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram928_run box27686_18_gram928_left_eq box27686_18_gram928_right_eq box27686_18_gram929_checked box27686_18_gram930_checked

def box27686_18_gram924 : Tree 12 := .split 20 0x98408493819384a098408493403184a098409143437184a743a7a0738073a07287a1a471a3717031 1 10 (103808708221115) box27686_18_gram925 box27686_18_gram928
private theorem box27686_18_gram924_checked : box27686_18_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram923_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram924_run box27686_18_gram924_left_eq box27686_18_gram924_right_eq box27686_18_gram925_checked box27686_18_gram928_checked

private def box27686_18_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram923_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_18_gram931_run0 : Option (Grid 12) := box27686_18_gram931_run0Rows.map Grid.ofRows
private theorem box27686_18_gram931_run0_eq : (box27686_18_gram923_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_18_gram931_run0 := by decide +kernel

private theorem box27686_18_gram931_run : box27686_18_gram923_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_18_gram931_run0 :=
  box27686_18_gram931_run0_eq

private def box27686_18_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram931_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram931_left : Option (Grid 12) := box27686_18_gram931_leftRows.map Grid.ofRows
private theorem box27686_18_gram931_left_eq : splitChild? row27686Orientation.signs box27686_18_gram931_run0 0 0 1 10 (103808708221115) false = box27686_18_gram931_left := by decide +kernel

private def box27686_18_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram931_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram931_right : Option (Grid 12) := box27686_18_gram931_rightRows.map Grid.ofRows
private theorem box27686_18_gram931_right_eq : splitChild? row27686Orientation.signs box27686_18_gram931_run0 0 0 1 10 (103808708221115) true = box27686_18_gram931_right := by decide +kernel

private def box27686_18_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram931_left.bind (run row27686Orientation.signs 14 0x84a787a14051632081735073607287a154715371817387a175a1a471))).map Grid.toRows)
private def box27686_18_gram932_run0 : Option (Grid 12) := box27686_18_gram932_run0Rows.map Grid.ofRows
private theorem box27686_18_gram932_run0_eq : (box27686_18_gram931_left.bind (run row27686Orientation.signs 14 0x84a787a14051632081735073607287a154715371817387a175a1a471)) = box27686_18_gram932_run0 := by decide +kernel

private theorem box27686_18_gram932_run : box27686_18_gram931_left.bind (run row27686Orientation.signs 14 0x84a787a14051632081735073607287a154715371817387a175a1a471) = box27686_18_gram932_run0 :=
  box27686_18_gram932_run0_eq

private def box27686_18_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram932_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram932_left : Option (Grid 12) := box27686_18_gram932_leftRows.map Grid.ofRows
private theorem box27686_18_gram932_left_eq : splitChild? row27686Orientation.signs box27686_18_gram932_run0 0 0 3 7 (82254508546925) false = box27686_18_gram932_left := by decide +kernel

private def box27686_18_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram932_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram932_right : Option (Grid 12) := box27686_18_gram932_rightRows.map Grid.ofRows
private theorem box27686_18_gram932_right_eq : splitChild? row27686Orientation.signs box27686_18_gram932_run0 0 0 3 7 (82254508546925) true = box27686_18_gram932_right := by decide +kernel

private def box27686_18_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram932_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6637596718671762196b86175978386717621984061a5817321738073a6537653635287a184a1327052738173a3717031))).map Grid.toRows)
private def box27686_18_gram933_run0 : Option (Grid 12) := box27686_18_gram933_run0Rows.map Grid.ofRows
private theorem box27686_18_gram933_run0_eq : (box27686_18_gram932_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6637596718671762196b86175978386717621984061a5817321738073a6537653635287a184a1327052738173a3717031)) = box27686_18_gram933_run0 := by decide +kernel

private theorem box27686_18_gram933_run : box27686_18_gram932_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6637596718671762196b86175978386717621984061a5817321738073a6537653635287a184a1327052738173a3717031) = box27686_18_gram933_run0 :=
  box27686_18_gram933_run0_eq

def box27686_18_gram933 : Tree 12 := .close 28 0x63b996b8b39898b6637596718671762196b86175978386717621984061a5817321738073a6537653635287a184a1327052738173a3717031
private theorem box27686_18_gram933_checked : box27686_18_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram932_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram933_run (by decide +kernel)

private def box27686_18_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram932_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b8867561759783857386217621984061a52173a65376539143635287a184a184a0327043a7827352738173a0738073a072a3717031))).map Grid.toRows)
private def box27686_18_gram934_run0 : Option (Grid 12) := box27686_18_gram934_run0Rows.map Grid.ofRows
private theorem box27686_18_gram934_run0_eq : (box27686_18_gram932_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b8867561759783857386217621984061a52173a65376539143635287a184a184a0327043a7827352738173a0738073a072a3717031)) = box27686_18_gram934_run0 := by decide +kernel

private def box27686_18_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram934_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_18_gram934_run32 : Option (Grid 12) := box27686_18_gram934_run32Rows.map Grid.ofRows
private theorem box27686_18_gram934_run32_eq : (box27686_18_gram934_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_18_gram934_run32 := by decide +kernel

private theorem box27686_18_gram934_run : box27686_18_gram932_right.bind (run row27686Orientation.signs 35 0x63b996b8b39898b6637596718671762196b8867561759783857386217621984061a52173a65376539143635287a184a184a0327043a7827352738173a0738073a072a3717031) = box27686_18_gram934_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b6637596718671762196b8867561759783857386217621984061a52173a65376539143635287a184a184a0327043a7827352738173a0738073a072a3717031 box27686_18_gram934_run0_eq (box27686_18_gram934_run32_eq)

def box27686_18_gram934 : Tree 12 := .close 35 0x63b996b8b39898b6637596718671762196b8867561759783857386217621984061a52173a65376539143635287a184a184a0327043a7827352738173a0738073a072a3717031
private theorem box27686_18_gram934_checked : box27686_18_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram932_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram934_run (by decide +kernel)

def box27686_18_gram932 : Tree 12 := .split 14 0x84a787a14051632081735073607287a154715371817387a175a1a471 3 7 (82254508546925) box27686_18_gram933 box27686_18_gram934
private theorem box27686_18_gram932_checked : box27686_18_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram931_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram932_run box27686_18_gram932_left_eq box27686_18_gram932_right_eq box27686_18_gram933_checked box27686_18_gram934_checked

private def box27686_18_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram931_right.bind (run row27686Orientation.signs 10 0x4031632043a78173607287a175a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram935_run0 : Option (Grid 12) := box27686_18_gram935_run0Rows.map Grid.ofRows
private theorem box27686_18_gram935_run0_eq : (box27686_18_gram931_right.bind (run row27686Orientation.signs 10 0x4031632043a78173607287a175a154a1a471a371)) = box27686_18_gram935_run0 := by decide +kernel

private theorem box27686_18_gram935_run : box27686_18_gram931_right.bind (run row27686Orientation.signs 10 0x4031632043a78173607287a175a154a1a471a371) = box27686_18_gram935_run0 :=
  box27686_18_gram935_run0_eq

private def box27686_18_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram935_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram935_left : Option (Grid 12) := box27686_18_gram935_leftRows.map Grid.ofRows
private theorem box27686_18_gram935_left_eq : splitChild? row27686Orientation.signs box27686_18_gram935_run0 0 0 3 7 (82254508546925) false = box27686_18_gram935_left := by decide +kernel

private def box27686_18_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram935_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram935_right : Option (Grid 12) := box27686_18_gram935_rightRows.map Grid.ofRows
private theorem box27686_18_gram935_right_eq : splitChild? row27686Orientation.signs box27686_18_gram935_run0 0 0 3 7 (82254508546925) true = box27686_18_gram935_right := by decide +kernel

private def box27686_18_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram935_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a19671867163717621984096b886756175857381738073975387a184a18671954185417621984061a5817321738073a65376539143635287a184a18471327084a743a787a35273817387a1a37153717031))).map Grid.toRows)
private def box27686_18_gram936_run0 : Option (Grid 12) := box27686_18_gram936_run0Rows.map Grid.ofRows
private theorem box27686_18_gram936_run0_eq : (box27686_18_gram935_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a19671867163717621984096b886756175857381738073975387a184a18671954185417621984061a5817321738073a65376539143635287a184a18471327084a743a787a35273817387a1a37153717031)) = box27686_18_gram936_run0 := by decide +kernel

private def box27686_18_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram936_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b69675978387a19671867163717621984096b886756175))).map Grid.toRows)
private def box27686_18_gram936_run32 : Option (Grid 12) := box27686_18_gram936_run32Rows.map Grid.ofRows
private theorem box27686_18_gram936_run32_eq : (box27686_18_gram936_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b69675978387a19671867163717621984096b886756175)) = box27686_18_gram936_run32 := by decide +kernel

private theorem box27686_18_gram936_run : box27686_18_gram935_left.bind (run row27686Orientation.signs 47 0x63b996b8b39898b69675978387a19671867163717621984096b886756175857381738073975387a184a18671954185417621984061a5817321738073a65376539143635287a184a18471327084a743a787a35273817387a1a37153717031) = box27686_18_gram936_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b69675978387a19671867163717621984096b886756175857381738073975387a184a18671954185417621984061a5817321738073a65376539143635287a184a18471327084a743a787a35273817387a1a37153717031 box27686_18_gram936_run0_eq (box27686_18_gram936_run32_eq)

def box27686_18_gram936 : Tree 12 := .close 47 0x63b996b8b39898b69675978387a19671867163717621984096b886756175857381738073975387a184a18671954185417621984061a5817321738073a65376539143635287a184a18471327084a743a787a35273817387a1a37153717031
private theorem box27686_18_gram936_checked : box27686_18_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram935_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram936_run (by decide +kernel)

private def box27686_18_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram935_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386717621984096b886756175817321738073975387a184a18671762132a0984061a58573a273817321738073a6537653635287a184a18571954184a0327052738173a07380739143a07287a18471a371537143717031))).map Grid.toRows)
private def box27686_18_gram937_run0 : Option (Grid 12) := box27686_18_gram937_run0Rows.map Grid.ofRows
private theorem box27686_18_gram937_run0_eq : (box27686_18_gram935_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386717621984096b886756175817321738073975387a184a18671762132a0984061a58573a273817321738073a6537653635287a184a18571954184a0327052738173a07380739143a07287a18471a371537143717031)) = box27686_18_gram937_run0 := by decide +kernel

private def box27686_18_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram937_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b696756375978386717621984096b886756175817321738073975387a1))).map Grid.toRows)
private def box27686_18_gram937_run32 : Option (Grid 12) := box27686_18_gram937_run32Rows.map Grid.ofRows
private theorem box27686_18_gram937_run32_eq : (box27686_18_gram937_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b696756375978386717621984096b886756175817321738073975387a1)) = box27686_18_gram937_run32 := by decide +kernel

private theorem box27686_18_gram937_run : box27686_18_gram935_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b696756375978386717621984096b886756175817321738073975387a184a18671762132a0984061a58573a273817321738073a6537653635287a184a18571954184a0327052738173a07380739143a07287a18471a371537143717031) = box27686_18_gram937_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b696756375978386717621984096b886756175817321738073975387a184a18671762132a0984061a58573a273817321738073a6537653635287a184a18571954184a0327052738173a07380739143a07287a18471a371537143717031 box27686_18_gram937_run0_eq (box27686_18_gram937_run32_eq)

def box27686_18_gram937 : Tree 12 := .close 50 0x63b996b8b39898b696756375978386717621984096b886756175817321738073975387a184a18671762132a0984061a58573a273817321738073a6537653635287a184a18571954184a0327052738173a07380739143a07287a18471a371537143717031
private theorem box27686_18_gram937_checked : box27686_18_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram935_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram937_run (by decide +kernel)

def box27686_18_gram935 : Tree 12 := .split 10 0x4031632043a78173607287a175a154a1a471a371 3 7 (82254508546925) box27686_18_gram936 box27686_18_gram937
private theorem box27686_18_gram935_checked : box27686_18_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram931_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram935_run box27686_18_gram935_left_eq box27686_18_gram935_right_eq box27686_18_gram936_checked box27686_18_gram937_checked

def box27686_18_gram931 : Tree 12 := .split 2 0x32707031 1 10 (103808708221115) box27686_18_gram932 box27686_18_gram935
private theorem box27686_18_gram931_checked : box27686_18_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram923_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram931_run box27686_18_gram931_left_eq box27686_18_gram931_right_eq box27686_18_gram932_checked box27686_18_gram935_checked

def box27686_18_gram923 : Tree 12 := .split 3 0x923087a3a371 1 7 (-34816164198943) box27686_18_gram924 box27686_18_gram931
theorem box27686_18_gram923_checked : box27686_18_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram913_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram923_run box27686_18_gram923_left_eq box27686_18_gram923_right_eq box27686_18_gram924_checked box27686_18_gram931_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
