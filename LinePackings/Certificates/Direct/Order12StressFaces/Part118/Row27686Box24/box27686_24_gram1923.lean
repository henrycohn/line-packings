module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1922_left.bind (run row27686Orientation.signs 8 0xa05150315341507354715371705175a1))).map Grid.toRows)
private def box27686_24_gram1923_run0 : Option (Grid 12) := box27686_24_gram1923_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1923_run0_eq : (box27686_24_gram1922_left.bind (run row27686Orientation.signs 8 0xa05150315341507354715371705175a1)) = box27686_24_gram1923_run0 := by decide +kernel

private theorem box27686_24_gram1923_run : box27686_24_gram1922_left.bind (run row27686Orientation.signs 8 0xa05150315341507354715371705175a1) = box27686_24_gram1923_run0 :=
  box27686_24_gram1923_run0_eq

private def box27686_24_gram1923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1923_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1923_left : Option (Grid 12) := box27686_24_gram1923_leftRows.map Grid.ofRows
private theorem box27686_24_gram1923_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1923_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1923_left := by decide +kernel

private def box27686_24_gram1923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1923_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1923_right : Option (Grid 12) := box27686_24_gram1923_rightRows.map Grid.ofRows
private theorem box27686_24_gram1923_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1923_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1923_right := by decide +kernel

private def box27686_24_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1923_left.bind (run row27686Orientation.signs 2 0x97419173))).map Grid.toRows)
private def box27686_24_gram1924_run0 : Option (Grid 12) := box27686_24_gram1924_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1924_run0_eq : (box27686_24_gram1923_left.bind (run row27686Orientation.signs 2 0x97419173)) = box27686_24_gram1924_run0 := by decide +kernel

private theorem box27686_24_gram1924_run : box27686_24_gram1923_left.bind (run row27686Orientation.signs 2 0x97419173) = box27686_24_gram1924_run0 :=
  box27686_24_gram1924_run0_eq

private def box27686_24_gram1924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1924_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1924_left : Option (Grid 12) := box27686_24_gram1924_leftRows.map Grid.ofRows
private theorem box27686_24_gram1924_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1924_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1924_left := by decide +kernel

private def box27686_24_gram1924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1924_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1924_right : Option (Grid 12) := box27686_24_gram1924_rightRows.map Grid.ofRows
private theorem box27686_24_gram1924_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1924_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1924_right := by decide +kernel

private def box27686_24_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1924_left.bind (run row27686Orientation.signs 22 0x84939840849384a09840807384a787a38493a07363725031403132709143a471a37153714371327175317031))).map Grid.toRows)
private def box27686_24_gram1925_run0 : Option (Grid 12) := box27686_24_gram1925_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1925_run0_eq : (box27686_24_gram1924_left.bind (run row27686Orientation.signs 22 0x84939840849384a09840807384a787a38493a07363725031403132709143a471a37153714371327175317031)) = box27686_24_gram1925_run0 := by decide +kernel

private theorem box27686_24_gram1925_run : box27686_24_gram1924_left.bind (run row27686Orientation.signs 22 0x84939840849384a09840807384a787a38493a07363725031403132709143a471a37153714371327175317031) = box27686_24_gram1925_run0 :=
  box27686_24_gram1925_run0_eq

private def box27686_24_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1925_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1925_left : Option (Grid 12) := box27686_24_gram1925_leftRows.map Grid.ofRows
private theorem box27686_24_gram1925_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1925_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1925_left := by decide +kernel

private def box27686_24_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1925_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1925_right : Option (Grid 12) := box27686_24_gram1925_rightRows.map Grid.ofRows
private theorem box27686_24_gram1925_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1925_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1925_right := by decide +kernel

private def box27686_24_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1925_left.bind (run row27686Orientation.signs 21 0xa980a94090a880a4a084807387a184a0849381938073984384a0a940984084a787a380a3a471a051a341))).map Grid.toRows)
private def box27686_24_gram1926_run0 : Option (Grid 12) := box27686_24_gram1926_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1926_run0_eq : (box27686_24_gram1925_left.bind (run row27686Orientation.signs 21 0xa980a94090a880a4a084807387a184a0849381938073984384a0a940984084a787a380a3a471a051a341)) = box27686_24_gram1926_run0 := by decide +kernel

private theorem box27686_24_gram1926_run : box27686_24_gram1925_left.bind (run row27686Orientation.signs 21 0xa980a94090a880a4a084807387a184a0849381938073984384a0a940984084a787a380a3a471a051a341) = box27686_24_gram1926_run0 :=
  box27686_24_gram1926_run0_eq

def box27686_24_gram1926 : Tree 12 := .close 21 0xa980a94090a880a4a084807387a184a0849381938073984384a0a940984084a787a380a3a471a051a341
private theorem box27686_24_gram1926_checked : box27686_24_gram1926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1925_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1926_run (by decide +kernel)

private def box27686_24_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1925_right.bind (run row27686Orientation.signs 32 0x98b6967596718621762182a0984086b996b896a5617590a38073a6218621762187a084a082a0a9409840974061a5807382718741a62187a084a061a5a983a2738073a65376536352a341403187a021308493819398735273807395439143637295714351a051503132709840974084a787a37653547153717051a34175a1a471))).map Grid.toRows)
private def box27686_24_gram1927_run0 : Option (Grid 12) := box27686_24_gram1927_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1927_run0_eq : (box27686_24_gram1925_right.bind (run row27686Orientation.signs 32 0x98b6967596718621762182a0984086b996b896a5617590a38073a6218621762187a084a082a0a9409840974061a5807382718741a62187a084a061a5a983a2738073a65376536352a341403187a021308493819398735273807395439143637295714351a051503132709840974084a787a37653547153717051a34175a1a471)) = box27686_24_gram1927_run0 := by decide +kernel

private def box27686_24_gram1927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1927_run0.bind (run row27686Orientation.signs 32 0x98b6967596718621762182a0984086b996b896a5617590a38073a6218621762187a084a082a0a9409840974061a5807382718741a62187a084a061a5a983a273))).map Grid.toRows)
private def box27686_24_gram1927_run32 : Option (Grid 12) := box27686_24_gram1927_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1927_run32_eq : (box27686_24_gram1927_run0.bind (run row27686Orientation.signs 32 0x98b6967596718621762182a0984086b996b896a5617590a38073a6218621762187a084a082a0a9409840974061a5807382718741a62187a084a061a5a983a273)) = box27686_24_gram1927_run32 := by decide +kernel

private theorem box27686_24_gram1927_run : box27686_24_gram1925_right.bind (run row27686Orientation.signs 64 0x98b6967596718621762182a0984086b996b896a5617590a38073a6218621762187a084a082a0a9409840974061a5807382718741a62187a084a061a5a983a2738073a65376536352a341403187a021308493819398735273807395439143637295714351a051503132709840974084a787a37653547153717051a34175a1a471) = box27686_24_gram1927_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x98b6967596718621762182a0984086b996b896a5617590a38073a6218621762187a084a082a0a9409840974061a5807382718741a62187a084a061a5a983a2738073a65376536352a341403187a021308493819398735273807395439143637295714351a051503132709840974084a787a37653547153717051a34175a1a471 box27686_24_gram1927_run0_eq (box27686_24_gram1927_run32_eq)

def box27686_24_gram1927 : Tree 12 := .close 64 0x98b6967596718621762182a0984086b996b896a5617590a38073a6218621762187a084a082a0a9409840974061a5807382718741a62187a084a061a5a983a2738073a65376536352a341403187a021308493819398735273807395439143637295714351a051503132709840974084a787a37653547153717051a34175a1a471
private theorem box27686_24_gram1927_checked : box27686_24_gram1927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1925_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1927_run (by decide +kernel)

def box27686_24_gram1925 : Tree 12 := .split 22 0x84939840849384a09840807384a787a38493a07363725031403132709143a471a37153714371327175317031 1 10 (128860601135484) box27686_24_gram1926 box27686_24_gram1927
private theorem box27686_24_gram1925_checked : box27686_24_gram1925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1924_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1925_run box27686_24_gram1925_left_eq box27686_24_gram1925_right_eq box27686_24_gram1926_checked box27686_24_gram1927_checked

private def box27686_24_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1924_right.bind (run row27686Orientation.signs 4 0x4031914343717031))).map Grid.toRows)
private def box27686_24_gram1928_run0 : Option (Grid 12) := box27686_24_gram1928_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1928_run0_eq : (box27686_24_gram1924_right.bind (run row27686Orientation.signs 4 0x4031914343717031)) = box27686_24_gram1928_run0 := by decide +kernel

private theorem box27686_24_gram1928_run : box27686_24_gram1924_right.bind (run row27686Orientation.signs 4 0x4031914343717031) = box27686_24_gram1928_run0 :=
  box27686_24_gram1928_run0_eq

private def box27686_24_gram1928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1928_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1928_left : Option (Grid 12) := box27686_24_gram1928_leftRows.map Grid.ofRows
private theorem box27686_24_gram1928_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1928_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1928_left := by decide +kernel

private def box27686_24_gram1928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1928_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1928_right : Option (Grid 12) := box27686_24_gram1928_rightRows.map Grid.ofRows
private theorem box27686_24_gram1928_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1928_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1928_right := by decide +kernel

private def box27686_24_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1928_left.bind (run row27686Orientation.signs 27 0x91739174978387a187418193917398409174978387a1874184a0819398a08493807398a0a940984084a787a380a3a073a471a371a051))).map Grid.toRows)
private def box27686_24_gram1929_run0 : Option (Grid 12) := box27686_24_gram1929_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1929_run0_eq : (box27686_24_gram1928_left.bind (run row27686Orientation.signs 27 0x91739174978387a187418193917398409174978387a1874184a0819398a08493807398a0a940984084a787a380a3a073a471a371a051)) = box27686_24_gram1929_run0 := by decide +kernel

private theorem box27686_24_gram1929_run : box27686_24_gram1928_left.bind (run row27686Orientation.signs 27 0x91739174978387a187418193917398409174978387a1874184a0819398a08493807398a0a940984084a787a380a3a073a471a371a051) = box27686_24_gram1929_run0 :=
  box27686_24_gram1929_run0_eq

def box27686_24_gram1929 : Tree 12 := .close 27 0x91739174978387a187418193917398409174978387a1874184a0819398a08493807398a0a940984084a787a380a3a073a471a371a051
private theorem box27686_24_gram1929_checked : box27686_24_gram1929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1928_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1929_run (by decide +kernel)

private def box27686_24_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1928_right.bind (run row27686Orientation.signs 10 0x984084a0807384a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram1930_run0 : Option (Grid 12) := box27686_24_gram1930_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1930_run0_eq : (box27686_24_gram1928_right.bind (run row27686Orientation.signs 10 0x984084a0807384a787a3a07375a1a471a371a051)) = box27686_24_gram1930_run0 := by decide +kernel

private theorem box27686_24_gram1930_run : box27686_24_gram1928_right.bind (run row27686Orientation.signs 10 0x984084a0807384a787a3a07375a1a471a371a051) = box27686_24_gram1930_run0 :=
  box27686_24_gram1930_run0_eq

private def box27686_24_gram1930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1930_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram1930_left : Option (Grid 12) := box27686_24_gram1930_leftRows.map Grid.ofRows
private theorem box27686_24_gram1930_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1930_run0 0 0 3 7 (72459287386114) false = box27686_24_gram1930_left := by decide +kernel

private def box27686_24_gram1930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1930_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram1930_right : Option (Grid 12) := box27686_24_gram1930_rightRows.map Grid.ofRows
private theorem box27686_24_gram1930_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1930_run0 0 0 3 7 (72459287386114) true = box27686_24_gram1930_right := by decide +kernel

private def box27686_24_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1930_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a596759671a62186217621984096b861a5a621862184a0984061a5827380738741a62184a061a597838073a6537653635287a195719740879381939873a27352732173637240313270974087a384937653914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1931_run0 : Option (Grid 12) := box27686_24_gram1931_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1931_run0_eq : (box27686_24_gram1930_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a596759671a62186217621984096b861a5a621862184a0984061a5827380738741a62184a061a597838073a6537653635287a195719740879381939873a27352732173637240313270974087a384937653914390436372a3715371437170313270)) = box27686_24_gram1931_run0 := by decide +kernel

private def box27686_24_gram1931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1931_run0.bind (run row27686Orientation.signs 22 0x8162826186b996b898b661a596759671a62186217621984096b861a5a621862184a0984061a5827380738741))).map Grid.toRows)
private def box27686_24_gram1931_run32 : Option (Grid 12) := box27686_24_gram1931_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1931_run32_eq : (box27686_24_gram1931_run0.bind (run row27686Orientation.signs 22 0x8162826186b996b898b661a596759671a62186217621984096b861a5a621862184a0984061a5827380738741)) = box27686_24_gram1931_run32 := by decide +kernel

private theorem box27686_24_gram1931_run : box27686_24_gram1930_left.bind (run row27686Orientation.signs 54 0x8162826186b996b898b661a596759671a62186217621984096b861a5a621862184a0984061a5827380738741a62184a061a597838073a6537653635287a195719740879381939873a27352732173637240313270974087a384937653914390436372a3715371437170313270) = box27686_24_gram1931_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8162826186b996b898b661a596759671a62186217621984096b861a5a621862184a0984061a5827380738741a62184a061a597838073a6537653635287a195719740879381939873a27352732173637240313270974087a384937653914390436372a3715371437170313270 box27686_24_gram1931_run0_eq (box27686_24_gram1931_run32_eq)

def box27686_24_gram1931 : Tree 12 := .close 54 0x8162826186b996b898b661a596759671a62186217621984096b861a5a621862184a0984061a5827380738741a62184a061a597838073a6537653635287a195719740879381939873a27352732173637240313270974087a384937653914390436372a3715371437170313270
private theorem box27686_24_gram1931_checked : box27686_24_gram1931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1930_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1931_run (by decide +kernel)

private def box27686_24_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1930_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896756175967186217621984061a582738741a62184a061a58073a62161a5a6537653635287a1957197408193a2735273217398436372a0515031403184a0327087a384938073765391436372a37153714371327170313270))).map Grid.toRows)
private def box27686_24_gram1932_run0 : Option (Grid 12) := box27686_24_gram1932_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1932_run0_eq : (box27686_24_gram1930_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896756175967186217621984061a582738741a62184a061a58073a62161a5a6537653635287a1957197408193a2735273217398436372a0515031403184a0327087a384938073765391436372a37153714371327170313270)) = box27686_24_gram1932_run0 := by decide +kernel

private def box27686_24_gram1932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1932_run0.bind (run row27686Orientation.signs 19 0x6082607276816081826186b996b896756175967186217621984061a582738741a62184a061a5))).map Grid.toRows)
private def box27686_24_gram1932_run32 : Option (Grid 12) := box27686_24_gram1932_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1932_run32_eq : (box27686_24_gram1932_run0.bind (run row27686Orientation.signs 19 0x6082607276816081826186b996b896756175967186217621984061a582738741a62184a061a5)) = box27686_24_gram1932_run32 := by decide +kernel

private theorem box27686_24_gram1932_run : box27686_24_gram1930_right.bind (run row27686Orientation.signs 51 0x6082607276816081826186b996b896756175967186217621984061a582738741a62184a061a58073a62161a5a6537653635287a1957197408193a2735273217398436372a0515031403184a0327087a384938073765391436372a37153714371327170313270) = box27686_24_gram1932_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x6082607276816081826186b996b896756175967186217621984061a582738741a62184a061a58073a62161a5a6537653635287a1957197408193a2735273217398436372a0515031403184a0327087a384938073765391436372a37153714371327170313270 box27686_24_gram1932_run0_eq (box27686_24_gram1932_run32_eq)

def box27686_24_gram1932 : Tree 12 := .close 51 0x6082607276816081826186b996b896756175967186217621984061a582738741a62184a061a58073a62161a5a6537653635287a1957197408193a2735273217398436372a0515031403184a0327087a384938073765391436372a37153714371327170313270
private theorem box27686_24_gram1932_checked : box27686_24_gram1932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1930_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1932_run (by decide +kernel)

def box27686_24_gram1930 : Tree 12 := .split 10 0x984084a0807384a787a3a07375a1a471a371a051 3 7 (72459287386114) box27686_24_gram1931 box27686_24_gram1932
private theorem box27686_24_gram1930_checked : box27686_24_gram1930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1928_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1930_run box27686_24_gram1930_left_eq box27686_24_gram1930_right_eq box27686_24_gram1931_checked box27686_24_gram1932_checked

def box27686_24_gram1928 : Tree 12 := .split 4 0x4031914343717031 1 10 (128860601135484) box27686_24_gram1929 box27686_24_gram1930
private theorem box27686_24_gram1928_checked : box27686_24_gram1928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1924_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1928_run box27686_24_gram1928_left_eq box27686_24_gram1928_right_eq box27686_24_gram1929_checked box27686_24_gram1930_checked

def box27686_24_gram1924 : Tree 12 := .split 2 0x97419173 1 7 (-83406183512807) box27686_24_gram1925 box27686_24_gram1928
private theorem box27686_24_gram1924_checked : box27686_24_gram1924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1923_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1924_run box27686_24_gram1924_left_eq box27686_24_gram1924_right_eq box27686_24_gram1925_checked box27686_24_gram1928_checked

private def box27686_24_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1923_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_24_gram1933_run0 : Option (Grid 12) := box27686_24_gram1933_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1933_run0_eq : (box27686_24_gram1923_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_24_gram1933_run0 := by decide +kernel

private theorem box27686_24_gram1933_run : box27686_24_gram1923_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_24_gram1933_run0 :=
  box27686_24_gram1933_run0_eq

private def box27686_24_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1933_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1933_left : Option (Grid 12) := box27686_24_gram1933_leftRows.map Grid.ofRows
private theorem box27686_24_gram1933_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1933_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1933_left := by decide +kernel

private def box27686_24_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1933_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1933_right : Option (Grid 12) := box27686_24_gram1933_rightRows.map Grid.ofRows
private theorem box27686_24_gram1933_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1933_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1933_right := by decide +kernel

private def box27686_24_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1933_left.bind (run row27686Orientation.signs 29 0x90a890a4a9838073a471a051a940984084a7a375a17587a380a3a07375a1a4715371a451a05154314031a375a17575a1a3715371437175317031))).map Grid.toRows)
private def box27686_24_gram1934_run0 : Option (Grid 12) := box27686_24_gram1934_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1934_run0_eq : (box27686_24_gram1933_left.bind (run row27686Orientation.signs 29 0x90a890a4a9838073a471a051a940984084a7a375a17587a380a3a07375a1a4715371a451a05154314031a375a17575a1a3715371437175317031)) = box27686_24_gram1934_run0 := by decide +kernel

private theorem box27686_24_gram1934_run : box27686_24_gram1933_left.bind (run row27686Orientation.signs 29 0x90a890a4a9838073a471a051a940984084a7a375a17587a380a3a07375a1a4715371a451a05154314031a375a17575a1a3715371437175317031) = box27686_24_gram1934_run0 :=
  box27686_24_gram1934_run0_eq

def box27686_24_gram1934 : Tree 12 := .close 29 0x90a890a4a9838073a471a051a940984084a7a375a17587a380a3a07375a1a4715371a451a05154314031a375a17575a1a3715371437175317031
private theorem box27686_24_gram1934_checked : box27686_24_gram1934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1933_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1934_run (by decide +kernel)

private def box27686_24_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1933_right.bind (run row27686Orientation.signs 5 0x97414031914343717031))).map Grid.toRows)
private def box27686_24_gram1935_run0 : Option (Grid 12) := box27686_24_gram1935_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1935_run0_eq : (box27686_24_gram1933_right.bind (run row27686Orientation.signs 5 0x97414031914343717031)) = box27686_24_gram1935_run0 := by decide +kernel

private theorem box27686_24_gram1935_run : box27686_24_gram1933_right.bind (run row27686Orientation.signs 5 0x97414031914343717031) = box27686_24_gram1935_run0 :=
  box27686_24_gram1935_run0_eq

private def box27686_24_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1935_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1935_left : Option (Grid 12) := box27686_24_gram1935_leftRows.map Grid.ofRows
private theorem box27686_24_gram1935_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1935_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1935_left := by decide +kernel

private def box27686_24_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1935_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1935_right : Option (Grid 12) := box27686_24_gram1935_rightRows.map Grid.ofRows
private theorem box27686_24_gram1935_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1935_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1935_right := by decide +kernel

private def box27686_24_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1935_left.bind (run row27686Orientation.signs 32 0x97a19731a98098407194a084917497839173807387a18731903184a0849098409174819397839173807387a19031917481939783917387a18741917481939783874184a091749783807387a1874184a084938193807398a0a940984084a787a380a3a073a471a371a051))).map Grid.toRows)
private def box27686_24_gram1936_run0 : Option (Grid 12) := box27686_24_gram1936_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1936_run0_eq : (box27686_24_gram1935_left.bind (run row27686Orientation.signs 32 0x97a19731a98098407194a084917497839173807387a18731903184a0849098409174819397839173807387a19031917481939783917387a18741917481939783874184a091749783807387a1874184a084938193807398a0a940984084a787a380a3a073a471a371a051)) = box27686_24_gram1936_run0 := by decide +kernel

private def box27686_24_gram1936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1936_run0.bind (run row27686Orientation.signs 21 0x97a19731a98098407194a084917497839173807387a18731903184a08490984091748193978391738073))).map Grid.toRows)
private def box27686_24_gram1936_run32 : Option (Grid 12) := box27686_24_gram1936_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1936_run32_eq : (box27686_24_gram1936_run0.bind (run row27686Orientation.signs 21 0x97a19731a98098407194a084917497839173807387a18731903184a08490984091748193978391738073)) = box27686_24_gram1936_run32 := by decide +kernel

private theorem box27686_24_gram1936_run : box27686_24_gram1935_left.bind (run row27686Orientation.signs 53 0x97a19731a98098407194a084917497839173807387a18731903184a0849098409174819397839173807387a19031917481939783917387a18741917481939783874184a091749783807387a1874184a084938193807398a0a940984084a787a380a3a073a471a371a051) = box27686_24_gram1936_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x97a19731a98098407194a084917497839173807387a18731903184a0849098409174819397839173807387a19031917481939783917387a18741917481939783874184a091749783807387a1874184a084938193807398a0a940984084a787a380a3a073a471a371a051 box27686_24_gram1936_run0_eq (box27686_24_gram1936_run32_eq)

def box27686_24_gram1936 : Tree 12 := .close 53 0x97a19731a98098407194a084917497839173807387a18731903184a0849098409174819397839173807387a19031917481939783917387a18741917481939783874184a091749783807387a1874184a084938193807398a0a940984084a787a380a3a073a471a371a051
private theorem box27686_24_gram1936_checked : box27686_24_gram1936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1935_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1936_run (by decide +kernel)

private def box27686_24_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1935_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758621762182a086b99675617580739671762187a0984061a58073a62187a084a061a580739571a62187a097408493819380737653954391436152403198a0a940213043a787a380a3a27352736372a3514351a0515031327054715371705175a1a471))).map Grid.toRows)
private def box27686_24_gram1937_run0 : Option (Grid 12) := box27686_24_gram1937_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1937_run0_eq : (box27686_24_gram1935_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758621762182a086b99675617580739671762187a0984061a58073a62187a084a061a580739571a62187a097408493819380737653954391436152403198a0a940213043a787a380a3a27352736372a3514351a0515031327054715371705175a1a471)) = box27686_24_gram1937_run0 := by decide +kernel

private def box27686_24_gram1937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1937_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696758621762182a086b99675617580739671762187a0984061a58073a62187a084a061a5))).map Grid.toRows)
private def box27686_24_gram1937_run32 : Option (Grid 12) := box27686_24_gram1937_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1937_run32_eq : (box27686_24_gram1937_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696758621762182a086b99675617580739671762187a0984061a58073a62187a084a061a5)) = box27686_24_gram1937_run32 := by decide +kernel

private theorem box27686_24_gram1937_run : box27686_24_gram1935_right.bind (run row27686Orientation.signs 53 0x86b996b898b696758621762182a086b99675617580739671762187a0984061a58073a62187a084a061a580739571a62187a097408493819380737653954391436152403198a0a940213043a787a380a3a27352736372a3514351a0515031327054715371705175a1a471) = box27686_24_gram1937_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b696758621762182a086b99675617580739671762187a0984061a58073a62187a084a061a580739571a62187a097408493819380737653954391436152403198a0a940213043a787a380a3a27352736372a3514351a0515031327054715371705175a1a471 box27686_24_gram1937_run0_eq (box27686_24_gram1937_run32_eq)

def box27686_24_gram1937 : Tree 12 := .close 53 0x86b996b898b696758621762182a086b99675617580739671762187a0984061a58073a62187a084a061a580739571a62187a097408493819380737653954391436152403198a0a940213043a787a380a3a27352736372a3514351a0515031327054715371705175a1a471
private theorem box27686_24_gram1937_checked : box27686_24_gram1937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1935_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1937_run (by decide +kernel)

def box27686_24_gram1935 : Tree 12 := .split 5 0x97414031914343717031 1 10 (128860601135484) box27686_24_gram1936 box27686_24_gram1937
private theorem box27686_24_gram1935_checked : box27686_24_gram1935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1933_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1935_run box27686_24_gram1935_left_eq box27686_24_gram1935_right_eq box27686_24_gram1936_checked box27686_24_gram1937_checked

def box27686_24_gram1933 : Tree 12 := .split 2 0x32717531 1 7 (-83406183512807) box27686_24_gram1934 box27686_24_gram1935
private theorem box27686_24_gram1933_checked : box27686_24_gram1933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1923_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1933_run box27686_24_gram1933_left_eq box27686_24_gram1933_right_eq box27686_24_gram1934_checked box27686_24_gram1935_checked

def box27686_24_gram1923 : Tree 12 := .split 8 0xa05150315341507354715371705175a1 3 7 (78370006716073) box27686_24_gram1924 box27686_24_gram1933
theorem box27686_24_gram1923_checked : box27686_24_gram1923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1922_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1923_run box27686_24_gram1923_left_eq box27686_24_gram1923_right_eq box27686_24_gram1924_checked box27686_24_gram1933_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
