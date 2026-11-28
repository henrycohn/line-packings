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
private def box27686_31_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram839_left.bind (run row27686Orientation.signs 5 0x50313270537143717031))).map Grid.toRows)
private def box27686_31_gram840_run0 : Option (Grid 12) := box27686_31_gram840_run0Rows.map Grid.ofRows
private theorem box27686_31_gram840_run0_eq : (box27686_31_gram839_left.bind (run row27686Orientation.signs 5 0x50313270537143717031)) = box27686_31_gram840_run0 := by decide +kernel

private theorem box27686_31_gram840_run : box27686_31_gram839_left.bind (run row27686Orientation.signs 5 0x50313270537143717031) = box27686_31_gram840_run0 :=
  box27686_31_gram840_run0_eq

private def box27686_31_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram840_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram840_left : Option (Grid 12) := box27686_31_gram840_leftRows.map Grid.ofRows
private theorem box27686_31_gram840_left_eq : splitChild? row27686Orientation.signs box27686_31_gram840_run0 0 0 1 10 (130764448847996) false = box27686_31_gram840_left := by decide +kernel

private def box27686_31_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram840_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram840_right : Option (Grid 12) := box27686_31_gram840_rightRows.map Grid.ofRows
private theorem box27686_31_gram840_right_eq : splitChild? row27686Orientation.signs box27686_31_gram840_run0 0 0 1 10 (130764448847996) true = box27686_31_gram840_right := by decide +kernel

private def box27686_31_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram840_left.bind (run row27686Orientation.signs 32 0xa940a983a051984084938073507370519840849398406320849350739853605284717051503187a38573847352738073507395435371a341a67587a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram841_run0 : Option (Grid 12) := box27686_31_gram841_run0Rows.map Grid.ofRows
private theorem box27686_31_gram841_run0_eq : (box27686_31_gram840_left.bind (run row27686Orientation.signs 32 0xa940a983a051984084938073507370519840849398406320849350739853605284717051503187a38573847352738073507395435371a341a67587a387a175a154a1a471a371)) = box27686_31_gram841_run0 := by decide +kernel

private def box27686_31_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram841_run0.bind (run row27686Orientation.signs 3 0xa940a983a051))).map Grid.toRows)
private def box27686_31_gram841_run32 : Option (Grid 12) := box27686_31_gram841_run32Rows.map Grid.ofRows
private theorem box27686_31_gram841_run32_eq : (box27686_31_gram841_run0.bind (run row27686Orientation.signs 3 0xa940a983a051)) = box27686_31_gram841_run32 := by decide +kernel

private theorem box27686_31_gram841_run : box27686_31_gram840_left.bind (run row27686Orientation.signs 35 0xa940a983a051984084938073507370519840849398406320849350739853605284717051503187a38573847352738073507395435371a341a67587a387a175a154a1a471a371) = box27686_31_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa940a983a051984084938073507370519840849398406320849350739853605284717051503187a38573847352738073507395435371a341a67587a387a175a154a1a471a371 box27686_31_gram841_run0_eq (box27686_31_gram841_run32_eq)

private def box27686_31_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram841_run32 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram841_left : Option (Grid 12) := box27686_31_gram841_leftRows.map Grid.ofRows
private theorem box27686_31_gram841_left_eq : splitChild? row27686Orientation.signs box27686_31_gram841_run32 0 0 3 7 (-7054349415458) false = box27686_31_gram841_left := by decide +kernel

private def box27686_31_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram841_run32 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram841_right : Option (Grid 12) := box27686_31_gram841_rightRows.map Grid.ofRows
private theorem box27686_31_gram841_right_eq : splitChild? row27686Orientation.signs box27686_31_gram841_run32 0 0 3 7 (-7054349415458) true = box27686_31_gram841_right := by decide +kernel

private def box27686_31_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram841_left.bind (run row27686Orientation.signs 30 0x9670a6758173765376326371874190a38493a9839873635260529840974090a352738173973150314031327087a3a07380739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram842_run0 : Option (Grid 12) := box27686_31_gram842_run0Rows.map Grid.ofRows
private theorem box27686_31_gram842_run0_eq : (box27686_31_gram841_left.bind (run row27686Orientation.signs 30 0x9670a6758173765376326371874190a38493a9839873635260529840974090a352738173973150314031327087a3a07380739143a371537143717031)) = box27686_31_gram842_run0 := by decide +kernel

private theorem box27686_31_gram842_run : box27686_31_gram841_left.bind (run row27686Orientation.signs 30 0x9670a6758173765376326371874190a38493a9839873635260529840974090a352738173973150314031327087a3a07380739143a371537143717031) = box27686_31_gram842_run0 :=
  box27686_31_gram842_run0_eq

private def box27686_31_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram842_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram842_left : Option (Grid 12) := box27686_31_gram842_leftRows.map Grid.ofRows
private theorem box27686_31_gram842_left_eq : splitChild? row27686Orientation.signs box27686_31_gram842_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram842_left := by decide +kernel

private def box27686_31_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram842_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram842_right : Option (Grid 12) := box27686_31_gram842_rightRows.map Grid.ofRows
private theorem box27686_31_gram842_right_eq : splitChild? row27686Orientation.signs box27686_31_gram842_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram842_right := by decide +kernel

private def box27686_31_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram842_left.bind (run row27686Orientation.signs 32 0x93a898b696a5957498a397839873a653635286213270a94086b961a587a396a395a382a3a983a2738273527381732173a073a653635275a1a4715471a3716371537187417031))).map Grid.toRows)
private def box27686_31_gram843_run0 : Option (Grid 12) := box27686_31_gram843_run0Rows.map Grid.ofRows
private theorem box27686_31_gram843_run0_eq : (box27686_31_gram842_left.bind (run row27686Orientation.signs 32 0x93a898b696a5957498a397839873a653635286213270a94086b961a587a396a395a382a3a983a2738273527381732173a073a653635275a1a4715471a3716371537187417031)) = box27686_31_gram843_run0 := by decide +kernel

private def box27686_31_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram843_run0.bind (run row27686Orientation.signs 3 0x93a898b696a5))).map Grid.toRows)
private def box27686_31_gram843_run32 : Option (Grid 12) := box27686_31_gram843_run32Rows.map Grid.ofRows
private theorem box27686_31_gram843_run32_eq : (box27686_31_gram843_run0.bind (run row27686Orientation.signs 3 0x93a898b696a5)) = box27686_31_gram843_run32 := by decide +kernel

private theorem box27686_31_gram843_run : box27686_31_gram842_left.bind (run row27686Orientation.signs 35 0x93a898b696a5957498a397839873a653635286213270a94086b961a587a396a395a382a3a983a2738273527381732173a073a653635275a1a4715471a3716371537187417031) = box27686_31_gram843_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x93a898b696a5957498a397839873a653635286213270a94086b961a587a396a395a382a3a983a2738273527381732173a073a653635275a1a4715471a3716371537187417031 box27686_31_gram843_run0_eq (box27686_31_gram843_run32_eq)

def box27686_31_gram843 : Tree 12 := .close 35 0x93a898b696a5957498a397839873a653635286213270a94086b961a587a396a395a382a3a983a2738273527381732173a073a653635275a1a4715471a3716371537187417031
private theorem box27686_31_gram843_checked : box27686_31_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram842_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram843_run (by decide +kernel)

private def box27686_31_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram842_right.bind (run row27686Orientation.signs 32 0x86216190914086b960a996b896a561a5a675957498a396a3978398739573827381732173a65363526052763296a15471537187415031403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a653635287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram844_run0 : Option (Grid 12) := box27686_31_gram844_run0Rows.map Grid.ofRows
private theorem box27686_31_gram844_run0_eq : (box27686_31_gram842_right.bind (run row27686Orientation.signs 32 0x86216190914086b960a996b896a561a5a675957498a396a3978398739573827381732173a65363526052763296a15471537187415031403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a653635287a175a1a471a371537143717031)) = box27686_31_gram844_run0 := by decide +kernel

private def box27686_31_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram844_run0.bind (run row27686Orientation.signs 22 0x86216190914086b960a996b896a561a5a675957498a396a3978398739573827381732173a653635260527632))).map Grid.toRows)
private def box27686_31_gram844_run32 : Option (Grid 12) := box27686_31_gram844_run32Rows.map Grid.ofRows
private theorem box27686_31_gram844_run32_eq : (box27686_31_gram844_run0.bind (run row27686Orientation.signs 22 0x86216190914086b960a996b896a561a5a675957498a396a3978398739573827381732173a653635260527632)) = box27686_31_gram844_run32 := by decide +kernel

private theorem box27686_31_gram844_run : box27686_31_gram842_right.bind (run row27686Orientation.signs 54 0x86216190914086b960a996b896a561a5a675957498a396a3978398739573827381732173a65363526052763296a15471537187415031403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a653635287a175a1a471a371537143717031) = box27686_31_gram844_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86216190914086b960a996b896a561a5a675957498a396a3978398739573827381732173a65363526052763296a15471537187415031403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a653635287a175a1a471a371537143717031 box27686_31_gram844_run0_eq (box27686_31_gram844_run32_eq)

def box27686_31_gram844 : Tree 12 := .close 54 0x86216190914086b960a996b896a561a5a675957498a396a3978398739573827381732173a65363526052763296a15471537187415031403186213270a940974061a597a387a382a390a38493a983a2738273527381732173a073a653635287a175a1a471a371537143717031
private theorem box27686_31_gram844_checked : box27686_31_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram842_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram844_run (by decide +kernel)

def box27686_31_gram842 : Tree 12 := .split 30 0x9670a6758173765376326371874190a38493a9839873635260529840974090a352738173973150314031327087a3a07380739143a371537143717031 1 7 (-92051113150989) box27686_31_gram843 box27686_31_gram844
private theorem box27686_31_gram842_checked : box27686_31_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram841_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram842_run box27686_31_gram842_left_eq box27686_31_gram842_right_eq box27686_31_gram843_checked box27686_31_gram844_checked

private def box27686_31_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram841_right.bind (run row27686Orientation.signs 32 0x86219670a94061a59873827381732173a6537653635260528741974090a384935273817340313270a940984097a387a390a380a3a983a073a371637143717031))).map Grid.toRows)
private def box27686_31_gram845_run0 : Option (Grid 12) := box27686_31_gram845_run0Rows.map Grid.ofRows
private theorem box27686_31_gram845_run0_eq : (box27686_31_gram841_right.bind (run row27686Orientation.signs 32 0x86219670a94061a59873827381732173a6537653635260528741974090a384935273817340313270a940984097a387a390a380a3a983a073a371637143717031)) = box27686_31_gram845_run0 := by decide +kernel

private theorem box27686_31_gram845_run : box27686_31_gram841_right.bind (run row27686Orientation.signs 32 0x86219670a94061a59873827381732173a6537653635260528741974090a384935273817340313270a940984097a387a390a380a3a983a073a371637143717031) = box27686_31_gram845_run0 :=
  box27686_31_gram845_run0_eq

private def box27686_31_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram845_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram845_left : Option (Grid 12) := box27686_31_gram845_leftRows.map Grid.ofRows
private theorem box27686_31_gram845_left_eq : splitChild? row27686Orientation.signs box27686_31_gram845_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram845_left := by decide +kernel

private def box27686_31_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram845_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram845_right : Option (Grid 12) := box27686_31_gram845_rightRows.map Grid.ofRows
private theorem box27686_31_gram845_right_eq : splitChild? row27686Orientation.signs box27686_31_gram845_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram845_right := by decide +kernel

private def box27686_31_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram845_left.bind (run row27686Orientation.signs 32 0x76838673768263528732537182618621327086b996b896a561a5957498a397a387a396a395a382a3a983a273527381732173a6537653635275a15471a371637153717031))).map Grid.toRows)
private def box27686_31_gram846_run0 : Option (Grid 12) := box27686_31_gram846_run0Rows.map Grid.ofRows
private theorem box27686_31_gram846_run0_eq : (box27686_31_gram845_left.bind (run row27686Orientation.signs 32 0x76838673768263528732537182618621327086b996b896a561a5957498a397a387a396a395a382a3a983a273527381732173a6537653635275a15471a371637153717031)) = box27686_31_gram846_run0 := by decide +kernel

private def box27686_31_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram846_run0.bind (run row27686Orientation.signs 2 0x76838673))).map Grid.toRows)
private def box27686_31_gram846_run32 : Option (Grid 12) := box27686_31_gram846_run32Rows.map Grid.ofRows
private theorem box27686_31_gram846_run32_eq : (box27686_31_gram846_run0.bind (run row27686Orientation.signs 2 0x76838673)) = box27686_31_gram846_run32 := by decide +kernel

private theorem box27686_31_gram846_run : box27686_31_gram845_left.bind (run row27686Orientation.signs 34 0x76838673768263528732537182618621327086b996b896a561a5957498a397a387a396a395a382a3a983a273527381732173a6537653635275a15471a371637153717031) = box27686_31_gram846_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x76838673768263528732537182618621327086b996b896a561a5957498a397a387a396a395a382a3a983a273527381732173a6537653635275a15471a371637153717031 box27686_31_gram846_run0_eq (box27686_31_gram846_run32_eq)

def box27686_31_gram846 : Tree 12 := .close 34 0x76838673768263528732537182618621327086b996b896a561a5957498a397a387a396a395a382a3a983a273527381732173a6537653635275a15471a371637153717031
private theorem box27686_31_gram846_checked : box27686_31_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram845_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram846_run (by decide +kernel)

private def box27686_31_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram845_right.bind (run row27686Orientation.signs 32 0x409898b696a5957498a3978395738073a6539843635284715471537170518041403186213270a94086b996a561a597a387a396a395a382a38493a983a2738273527381732173a0735073a6539543635275a1a4715471a37163715371437187417031))).map Grid.toRows)
private def box27686_31_gram847_run0 : Option (Grid 12) := box27686_31_gram847_run0Rows.map Grid.ofRows
private theorem box27686_31_gram847_run0_eq : (box27686_31_gram845_right.bind (run row27686Orientation.signs 32 0x409898b696a5957498a3978395738073a6539843635284715471537170518041403186213270a94086b996a561a597a387a396a395a382a38493a983a2738273527381732173a0735073a6539543635275a1a4715471a37163715371437187417031)) = box27686_31_gram847_run0 := by decide +kernel

private def box27686_31_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram847_run0.bind (run row27686Orientation.signs 17 0x409898b696a5957498a3978395738073a65398436352847154715371705180414031))).map Grid.toRows)
private def box27686_31_gram847_run32 : Option (Grid 12) := box27686_31_gram847_run32Rows.map Grid.ofRows
private theorem box27686_31_gram847_run32_eq : (box27686_31_gram847_run0.bind (run row27686Orientation.signs 17 0x409898b696a5957498a3978395738073a65398436352847154715371705180414031)) = box27686_31_gram847_run32 := by decide +kernel

private theorem box27686_31_gram847_run : box27686_31_gram845_right.bind (run row27686Orientation.signs 49 0x409898b696a5957498a3978395738073a6539843635284715471537170518041403186213270a94086b996a561a597a387a396a395a382a38493a983a2738273527381732173a0735073a6539543635275a1a4715471a37163715371437187417031) = box27686_31_gram847_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x409898b696a5957498a3978395738073a6539843635284715471537170518041403186213270a94086b996a561a597a387a396a395a382a38493a983a2738273527381732173a0735073a6539543635275a1a4715471a37163715371437187417031 box27686_31_gram847_run0_eq (box27686_31_gram847_run32_eq)

def box27686_31_gram847 : Tree 12 := .close 49 0x409898b696a5957498a3978395738073a6539843635284715471537170518041403186213270a94086b996a561a597a387a396a395a382a38493a983a2738273527381732173a0735073a6539543635275a1a4715471a37163715371437187417031
private theorem box27686_31_gram847_checked : box27686_31_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram845_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram847_run (by decide +kernel)

def box27686_31_gram845 : Tree 12 := .split 32 0x86219670a94061a59873827381732173a6537653635260528741974090a384935273817340313270a940984097a387a390a380a3a983a073a371637143717031 1 7 (-92051113150989) box27686_31_gram846 box27686_31_gram847
private theorem box27686_31_gram845_checked : box27686_31_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram841_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram845_run box27686_31_gram845_left_eq box27686_31_gram845_right_eq box27686_31_gram846_checked box27686_31_gram847_checked

def box27686_31_gram841 : Tree 12 := .split 35 0xa940a983a051984084938073507370519840849398406320849350739853605284717051503187a38573847352738073507395435371a341a67587a387a175a154a1a471a371 3 7 (-7054349415458) box27686_31_gram842 box27686_31_gram845
private theorem box27686_31_gram841_checked : box27686_31_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram840_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram841_run box27686_31_gram841_left_eq box27686_31_gram841_right_eq box27686_31_gram842_checked box27686_31_gram845_checked

private def box27686_31_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram840_right.bind (run row27686Orientation.signs 11 0x605284a787a352739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram848_run0 : Option (Grid 12) := box27686_31_gram848_run0Rows.map Grid.ofRows
private theorem box27686_31_gram848_run0_eq : (box27686_31_gram840_right.bind (run row27686Orientation.signs 11 0x605284a787a352739853954387a175a154a1a471a371)) = box27686_31_gram848_run0 := by decide +kernel

private theorem box27686_31_gram848_run : box27686_31_gram840_right.bind (run row27686Orientation.signs 11 0x605284a787a352739853954387a175a154a1a471a371) = box27686_31_gram848_run0 :=
  box27686_31_gram848_run0_eq

private def box27686_31_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram848_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram848_left : Option (Grid 12) := box27686_31_gram848_leftRows.map Grid.ofRows
private theorem box27686_31_gram848_left_eq : splitChild? row27686Orientation.signs box27686_31_gram848_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram848_left := by decide +kernel

private def box27686_31_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram848_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram848_right : Option (Grid 12) := box27686_31_gram848_rightRows.map Grid.ofRows
private theorem box27686_31_gram848_right_eq : splitChild? row27686Orientation.signs box27686_31_gram848_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram848_right := by decide +kernel

private def box27686_31_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram848_left.bind (run row27686Orientation.signs 17 0x984090a38493a940984052738073847140313270632087a375a38493a073a3717031))).map Grid.toRows)
private def box27686_31_gram849_run0 : Option (Grid 12) := box27686_31_gram849_run0Rows.map Grid.ofRows
private theorem box27686_31_gram849_run0_eq : (box27686_31_gram848_left.bind (run row27686Orientation.signs 17 0x984090a38493a940984052738073847140313270632087a375a38493a073a3717031)) = box27686_31_gram849_run0 := by decide +kernel

private theorem box27686_31_gram849_run : box27686_31_gram848_left.bind (run row27686Orientation.signs 17 0x984090a38493a940984052738073847140313270632087a375a38493a073a3717031) = box27686_31_gram849_run0 :=
  box27686_31_gram849_run0_eq

private def box27686_31_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram849_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram849_left : Option (Grid 12) := box27686_31_gram849_leftRows.map Grid.ofRows
private theorem box27686_31_gram849_left_eq : splitChild? row27686Orientation.signs box27686_31_gram849_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram849_left := by decide +kernel

private def box27686_31_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram849_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram849_right : Option (Grid 12) := box27686_31_gram849_rightRows.map Grid.ofRows
private theorem box27686_31_gram849_right_eq : splitChild? row27686Orientation.signs box27686_31_gram849_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram849_right := by decide +kernel

private def box27686_31_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram849_left.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b661a5a6759873967391735073a653769263526052763250318621632192a0a940974086b964a561a596a392a39873a2738273527381732173a6536352967154715371874140313270a940974061a5a67597a387a375a390a38493a98352738173a073a65376539143635275a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram850_run0 : Option (Grid 12) := box27686_31_gram850_run0Rows.map Grid.ofRows
private theorem box27686_31_gram850_run0_eq : (box27686_31_gram849_left.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b661a5a6759873967391735073a653769263526052763250318621632192a0a940974086b964a561a596a392a39873a2738273527381732173a6536352967154715371874140313270a940974061a5a67597a387a375a390a38493a98352738173a073a65376539143635275a1a4718471a3716371537143717031)) = box27686_31_gram850_run0 := by decide +kernel

private def box27686_31_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram850_run0.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b661a5a6759873967391735073a653769263526052763250318621632192a0a940974086b964a561a596a392a39873a2738273527381732173a653))).map Grid.toRows)
private def box27686_31_gram850_run32 : Option (Grid 12) := box27686_31_gram850_run32Rows.map Grid.ofRows
private theorem box27686_31_gram850_run32_eq : (box27686_31_gram850_run0.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b661a5a6759873967391735073a653769263526052763250318621632192a0a940974086b964a561a596a392a39873a2738273527381732173a653)) = box27686_31_gram850_run32 := by decide +kernel

private def box27686_31_gram850_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram850_run32.bind (run row27686Orientation.signs 5 0x643164906190645063a9))).map Grid.toRows)
private def box27686_31_gram850_run64 : Option (Grid 12) := box27686_31_gram850_run64Rows.map Grid.ofRows
private theorem box27686_31_gram850_run64_eq : (box27686_31_gram850_run32.bind (run row27686Orientation.signs 5 0x643164906190645063a9)) = box27686_31_gram850_run64 := by decide +kernel

private theorem box27686_31_gram850_run : box27686_31_gram849_left.bind (run row27686Orientation.signs 69 0x643164906190645063a960a996b898b661a5a6759873967391735073a653769263526052763250318621632192a0a940974086b964a561a596a392a39873a2738273527381732173a6536352967154715371874140313270a940974061a5a67597a387a375a390a38493a98352738173a073a65376539143635275a1a4718471a3716371537143717031) = box27686_31_gram850_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x643164906190645063a960a996b898b661a5a6759873967391735073a653769263526052763250318621632192a0a940974086b964a561a596a392a39873a2738273527381732173a6536352967154715371874140313270a940974061a5a67597a387a375a390a38493a98352738173a073a65376539143635275a1a4718471a3716371537143717031 box27686_31_gram850_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x643164906190645063a960a996b898b661a5a6759873967391735073a653769263526052763250318621632192a0a940974086b964a561a596a392a39873a2738273527381732173a653 box27686_31_gram850_run32_eq (box27686_31_gram850_run64_eq))

def box27686_31_gram850 : Tree 12 := .close 69 0x643164906190645063a960a996b898b661a5a6759873967391735073a653769263526052763250318621632192a0a940974086b964a561a596a392a39873a2738273527381732173a6536352967154715371874140313270a940974061a5a67597a387a375a390a38493a98352738173a073a65376539143635275a1a4718471a3716371537143717031
private theorem box27686_31_gram850_checked : box27686_31_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram849_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram850_run (by decide +kernel)

private def box27686_31_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram849_right.bind (run row27686Orientation.signs 32 0x9265957492a35273a953975395629652753292a0529692a396739573a2735273a07376926352763295715471537170515031632192a03270a94097409140961061a575a392a390a3a27352732173a073a6536352605253717051503140313270a94097a375a390a35273a0735073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram851_run0 : Option (Grid 12) := box27686_31_gram851_run0Rows.map Grid.ofRows
private theorem box27686_31_gram851_run0_eq : (box27686_31_gram849_right.bind (run row27686Orientation.signs 32 0x9265957492a35273a953975395629652753292a0529692a396739573a2735273a07376926352763295715471537170515031632192a03270a94097409140961061a575a392a390a3a27352732173a073a6536352605253717051503140313270a94097a375a390a35273a0735073914375a1a471a371537143717031)) = box27686_31_gram851_run0 := by decide +kernel

private def box27686_31_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram851_run0.bind (run row27686Orientation.signs 30 0x9265957492a35273a953975395629652753292a0529692a396739573a2735273a07376926352763295715471537170515031632192a03270a9409740))).map Grid.toRows)
private def box27686_31_gram851_run32 : Option (Grid 12) := box27686_31_gram851_run32Rows.map Grid.ofRows
private theorem box27686_31_gram851_run32_eq : (box27686_31_gram851_run0.bind (run row27686Orientation.signs 30 0x9265957492a35273a953975395629652753292a0529692a396739573a2735273a07376926352763295715471537170515031632192a03270a9409740)) = box27686_31_gram851_run32 := by decide +kernel

private theorem box27686_31_gram851_run : box27686_31_gram849_right.bind (run row27686Orientation.signs 62 0x9265957492a35273a953975395629652753292a0529692a396739573a2735273a07376926352763295715471537170515031632192a03270a94097409140961061a575a392a390a3a27352732173a073a6536352605253717051503140313270a94097a375a390a35273a0735073914375a1a471a371537143717031) = box27686_31_gram851_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x9265957492a35273a953975395629652753292a0529692a396739573a2735273a07376926352763295715471537170515031632192a03270a94097409140961061a575a392a390a3a27352732173a073a6536352605253717051503140313270a94097a375a390a35273a0735073914375a1a471a371537143717031 box27686_31_gram851_run0_eq (box27686_31_gram851_run32_eq)

def box27686_31_gram851 : Tree 12 := .close 62 0x9265957492a35273a953975395629652753292a0529692a396739573a2735273a07376926352763295715471537170515031632192a03270a94097409140961061a575a392a390a3a27352732173a073a6536352605253717051503140313270a94097a375a390a35273a0735073914375a1a471a371537143717031
private theorem box27686_31_gram851_checked : box27686_31_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram849_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram851_run (by decide +kernel)

def box27686_31_gram849 : Tree 12 := .split 17 0x984090a38493a940984052738073847140313270632087a375a38493a073a3717031 1 7 (-92051113150989) box27686_31_gram850 box27686_31_gram851
private theorem box27686_31_gram849_checked : box27686_31_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram848_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram849_run box27686_31_gram849_left_eq box27686_31_gram849_right_eq box27686_31_gram850_checked box27686_31_gram851_checked

private def box27686_31_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram848_right.bind (run row27686Orientation.signs 15 0xa940984084938471403132709840632084935273a0738073437170313270))).map Grid.toRows)
private def box27686_31_gram852_run0 : Option (Grid 12) := box27686_31_gram852_run0Rows.map Grid.ofRows
private theorem box27686_31_gram852_run0_eq : (box27686_31_gram848_right.bind (run row27686Orientation.signs 15 0xa940984084938471403132709840632084935273a0738073437170313270)) = box27686_31_gram852_run0 := by decide +kernel

private theorem box27686_31_gram852_run : box27686_31_gram848_right.bind (run row27686Orientation.signs 15 0xa940984084938471403132709840632084935273a0738073437170313270) = box27686_31_gram852_run0 :=
  box27686_31_gram852_run0_eq

private def box27686_31_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram852_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram852_left : Option (Grid 12) := box27686_31_gram852_leftRows.map Grid.ofRows
private theorem box27686_31_gram852_left_eq : splitChild? row27686Orientation.signs box27686_31_gram852_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram852_left := by decide +kernel

private def box27686_31_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram852_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram852_right : Option (Grid 12) := box27686_31_gram852_rightRows.map Grid.ofRows
private theorem box27686_31_gram852_right_eq : splitChild? row27686Orientation.signs box27686_31_gram852_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram852_right := by decide +kernel

private def box27686_31_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram852_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673769263528621974086b961a596a392a39873a2738273527381732173a6536352967140313270a940974061a5a67597a387a3a9835273a073a653765391439043635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram853_run0 : Option (Grid 12) := box27686_31_gram853_run0Rows.map Grid.ofRows
private theorem box27686_31_gram853_run0_eq : (box27686_31_gram852_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673769263528621974086b961a596a392a39873a2738273527381732173a6536352967140313270a940974061a5a67597a387a3a9835273a073a653765391439043635275a1a3716371537143717031)) = box27686_31_gram853_run0 := by decide +kernel

private def box27686_31_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram853_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b698739673769263528621974086b961a596a3))).map Grid.toRows)
private def box27686_31_gram853_run32 : Option (Grid 12) := box27686_31_gram853_run32Rows.map Grid.ofRows
private theorem box27686_31_gram853_run32_eq : (box27686_31_gram853_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b698739673769263528621974086b961a596a3)) = box27686_31_gram853_run32 := by decide +kernel

private theorem box27686_31_gram853_run : box27686_31_gram852_left.bind (run row27686Orientation.signs 44 0x63b8b39898b698739673769263528621974086b961a596a392a39873a2738273527381732173a6536352967140313270a940974061a5a67597a387a3a9835273a073a653765391439043635275a1a3716371537143717031) = box27686_31_gram853_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b698739673769263528621974086b961a596a392a39873a2738273527381732173a6536352967140313270a940974061a5a67597a387a3a9835273a073a653765391439043635275a1a3716371537143717031 box27686_31_gram853_run0_eq (box27686_31_gram853_run32_eq)

def box27686_31_gram853 : Tree 12 := .close 44 0x63b8b39898b698739673769263528621974086b961a596a392a39873a2738273527381732173a6536352967140313270a940974061a5a67597a387a3a9835273a073a653765391439043635275a1a3716371537143717031
private theorem box27686_31_gram853_checked : box27686_31_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram852_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram853_run (by decide +kernel)

private def box27686_31_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram852_right.bind (run row27686Orientation.signs 32 0x64a0a69064906450a94060a996b898b698739673635260527632862176216321974086b964a561a596a3987382735273817321735073a653765363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram854_run0 : Option (Grid 12) := box27686_31_gram854_run0Rows.map Grid.ofRows
private theorem box27686_31_gram854_run0_eq : (box27686_31_gram852_right.bind (run row27686Orientation.signs 32 0x64a0a69064906450a94060a996b898b698739673635260527632862176216321974086b964a561a596a3987382735273817321735073a653765363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_31_gram854_run0 := by decide +kernel

private def box27686_31_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram854_run0.bind (run row27686Orientation.signs 24 0x64a0a69064906450a94060a996b898b698739673635260527632862176216321974086b964a561a596a3987382735273))).map Grid.toRows)
private def box27686_31_gram854_run32 : Option (Grid 12) := box27686_31_gram854_run32Rows.map Grid.ofRows
private theorem box27686_31_gram854_run32_eq : (box27686_31_gram854_run0.bind (run row27686Orientation.signs 24 0x64a0a69064906450a94060a996b898b698739673635260527632862176216321974086b964a561a596a3987382735273)) = box27686_31_gram854_run32 := by decide +kernel

private theorem box27686_31_gram854_run : box27686_31_gram852_right.bind (run row27686Orientation.signs 56 0x64a0a69064906450a94060a996b898b698739673635260527632862176216321974086b964a561a596a3987382735273817321735073a653765363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_31_gram854_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x64a0a69064906450a94060a996b898b698739673635260527632862176216321974086b964a561a596a3987382735273817321735073a653765363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_31_gram854_run0_eq (box27686_31_gram854_run32_eq)

def box27686_31_gram854 : Tree 12 := .close 56 0x64a0a69064906450a94060a996b898b698739673635260527632862176216321974086b964a561a596a3987382735273817321735073a653765363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_31_gram854_checked : box27686_31_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram852_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram854_run (by decide +kernel)

def box27686_31_gram852 : Tree 12 := .split 15 0xa940984084938471403132709840632084935273a0738073437170313270 1 7 (-92051113150989) box27686_31_gram853 box27686_31_gram854
private theorem box27686_31_gram852_checked : box27686_31_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram848_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram852_run box27686_31_gram852_left_eq box27686_31_gram852_right_eq box27686_31_gram853_checked box27686_31_gram854_checked

def box27686_31_gram848 : Tree 12 := .split 11 0x605284a787a352739853954387a175a154a1a471a371 3 7 (-7054349415458) box27686_31_gram849 box27686_31_gram852
private theorem box27686_31_gram848_checked : box27686_31_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram840_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram848_run box27686_31_gram848_left_eq box27686_31_gram848_right_eq box27686_31_gram849_checked box27686_31_gram852_checked

def box27686_31_gram840 : Tree 12 := .split 5 0x50313270537143717031 1 10 (130764448847996) box27686_31_gram841 box27686_31_gram848
theorem box27686_31_gram840_checked : box27686_31_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram839_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram840_run box27686_31_gram840_left_eq box27686_31_gram840_right_eq box27686_31_gram841_checked box27686_31_gram848_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
