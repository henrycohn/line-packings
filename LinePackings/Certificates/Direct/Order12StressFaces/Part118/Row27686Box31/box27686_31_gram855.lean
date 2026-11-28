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
private def box27686_31_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram839_right.bind (run row27686Orientation.signs 8 0x6320605250315273327075a153717031))).map Grid.toRows)
private def box27686_31_gram855_run0 : Option (Grid 12) := box27686_31_gram855_run0Rows.map Grid.ofRows
private theorem box27686_31_gram855_run0_eq : (box27686_31_gram839_right.bind (run row27686Orientation.signs 8 0x6320605250315273327075a153717031)) = box27686_31_gram855_run0 := by decide +kernel

private theorem box27686_31_gram855_run : box27686_31_gram839_right.bind (run row27686Orientation.signs 8 0x6320605250315273327075a153717031) = box27686_31_gram855_run0 :=
  box27686_31_gram855_run0_eq

private def box27686_31_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram855_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram855_left : Option (Grid 12) := box27686_31_gram855_leftRows.map Grid.ofRows
private theorem box27686_31_gram855_left_eq : splitChild? row27686Orientation.signs box27686_31_gram855_run0 0 0 1 10 (130764448847996) false = box27686_31_gram855_left := by decide +kernel

private def box27686_31_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram855_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram855_right : Option (Grid 12) := box27686_31_gram855_rightRows.map Grid.ofRows
private theorem box27686_31_gram855_right_eq : splitChild? row27686Orientation.signs box27686_31_gram855_run0 0 0 1 10 (130764448847996) true = box27686_31_gram855_right := by decide +kernel

private def box27686_31_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram855_left.bind (run row27686Orientation.signs 6 0x84a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram856_run0 : Option (Grid 12) := box27686_31_gram856_run0Rows.map Grid.ofRows
private theorem box27686_31_gram856_run0_eq : (box27686_31_gram855_left.bind (run row27686Orientation.signs 6 0x84a787a387a175a1a471a371)) = box27686_31_gram856_run0 := by decide +kernel

private theorem box27686_31_gram856_run : box27686_31_gram855_left.bind (run row27686Orientation.signs 6 0x84a787a387a175a1a471a371) = box27686_31_gram856_run0 :=
  box27686_31_gram856_run0_eq

private def box27686_31_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram856_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram856_left : Option (Grid 12) := box27686_31_gram856_leftRows.map Grid.ofRows
private theorem box27686_31_gram856_left_eq : splitChild? row27686Orientation.signs box27686_31_gram856_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram856_left := by decide +kernel

private def box27686_31_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram856_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram856_right : Option (Grid 12) := box27686_31_gram856_rightRows.map Grid.ofRows
private theorem box27686_31_gram856_right_eq : splitChild? row27686Orientation.signs box27686_31_gram856_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram856_right := by decide +kernel

private def box27686_31_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram856_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635291403210527321736371403132709143a371537143717031))).map Grid.toRows)
private def box27686_31_gram857_run0 : Option (Grid 12) := box27686_31_gram857_run0Rows.map Grid.ofRows
private theorem box27686_31_gram857_run0_eq : (box27686_31_gram856_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635291403210527321736371403132709143a371537143717031)) = box27686_31_gram857_run0 := by decide +kernel

private theorem box27686_31_gram857_run : box27686_31_gram856_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635291403210527321736371403132709143a371537143717031) = box27686_31_gram857_run0 :=
  box27686_31_gram857_run0_eq

private def box27686_31_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram857_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram857_left : Option (Grid 12) := box27686_31_gram857_leftRows.map Grid.ofRows
private theorem box27686_31_gram857_left_eq : splitChild? row27686Orientation.signs box27686_31_gram857_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram857_left := by decide +kernel

private def box27686_31_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram857_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram857_right : Option (Grid 12) := box27686_31_gram857_rightRows.map Grid.ofRows
private theorem box27686_31_gram857_right_eq : splitChild? row27686Orientation.signs box27686_31_gram857_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram857_right := by decide +kernel

private def box27686_31_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram857_left.bind (run row27686Orientation.signs 31 0x98b696836352862186b996a3a9839873827352738173637197313270a9409840a67587a380a32173a0739143763275a19671a4718471a371437197317031))).map Grid.toRows)
private def box27686_31_gram858_run0 : Option (Grid 12) := box27686_31_gram858_run0Rows.map Grid.ofRows
private theorem box27686_31_gram858_run0_eq : (box27686_31_gram857_left.bind (run row27686Orientation.signs 31 0x98b696836352862186b996a3a9839873827352738173637197313270a9409840a67587a380a32173a0739143763275a19671a4718471a371437197317031)) = box27686_31_gram858_run0 := by decide +kernel

private theorem box27686_31_gram858_run : box27686_31_gram857_left.bind (run row27686Orientation.signs 31 0x98b696836352862186b996a3a9839873827352738173637197313270a9409840a67587a380a32173a0739143763275a19671a4718471a371437197317031) = box27686_31_gram858_run0 :=
  box27686_31_gram858_run0_eq

def box27686_31_gram858 : Tree 12 := .close 31 0x98b696836352862186b996a3a9839873827352738173637197313270a9409840a67587a380a32173a0739143763275a19671a4718471a371437197317031
private theorem box27686_31_gram858_checked : box27686_31_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram857_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram858_run (by decide +kernel)

private def box27686_31_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram857_right.bind (run row27686Orientation.signs 32 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a653635263715371973140313270a9409840a67587a375a380a35273a0739143763275a196718471a371437197317031))).map Grid.toRows)
private def box27686_31_gram859_run0 : Option (Grid 12) := box27686_31_gram859_run0Rows.map Grid.ofRows
private theorem box27686_31_gram859_run0_eq : (box27686_31_gram857_right.bind (run row27686Orientation.signs 32 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a653635263715371973140313270a9409840a67587a375a380a35273a0739143763275a196718471a371437197317031)) = box27686_31_gram859_run0 := by decide +kernel

private def box27686_31_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram859_run0.bind (run row27686Orientation.signs 10 0x98b69683987363528621974086b961a596a382a3))).map Grid.toRows)
private def box27686_31_gram859_run32 : Option (Grid 12) := box27686_31_gram859_run32Rows.map Grid.ofRows
private theorem box27686_31_gram859_run32_eq : (box27686_31_gram859_run0.bind (run row27686Orientation.signs 10 0x98b69683987363528621974086b961a596a382a3)) = box27686_31_gram859_run32 := by decide +kernel

private theorem box27686_31_gram859_run : box27686_31_gram857_right.bind (run row27686Orientation.signs 42 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a653635263715371973140313270a9409840a67587a375a380a35273a0739143763275a196718471a371437197317031) = box27686_31_gram859_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a653635263715371973140313270a9409840a67587a375a380a35273a0739143763275a196718471a371437197317031 box27686_31_gram859_run0_eq (box27686_31_gram859_run32_eq)

def box27686_31_gram859 : Tree 12 := .close 42 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a653635263715371973140313270a9409840a67587a375a380a35273a0739143763275a196718471a371437197317031
private theorem box27686_31_gram859_checked : box27686_31_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram857_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram859_run (by decide +kernel)

def box27686_31_gram857 : Tree 12 := .split 16 0x61a5a6537653635291403210527321736371403132709143a371537143717031 1 7 (-80846566055899) box27686_31_gram858 box27686_31_gram859
private theorem box27686_31_gram857_checked : box27686_31_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram856_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram857_run box27686_31_gram857_left_eq box27686_31_gram857_right_eq box27686_31_gram858_checked box27686_31_gram859_checked

private def box27686_31_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram856_right.bind (run row27686Orientation.signs 32 0x61a59840a67552732173a653765376329140321090a38493a9832173635287a1a940984032105273817321738073847153714031327087a375a3a0739143a37143717031))).map Grid.toRows)
private def box27686_31_gram860_run0 : Option (Grid 12) := box27686_31_gram860_run0Rows.map Grid.ofRows
private theorem box27686_31_gram860_run0_eq : (box27686_31_gram856_right.bind (run row27686Orientation.signs 32 0x61a59840a67552732173a653765376329140321090a38493a9832173635287a1a940984032105273817321738073847153714031327087a375a3a0739143a37143717031)) = box27686_31_gram860_run0 := by decide +kernel

private def box27686_31_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram860_run0.bind (run row27686Orientation.signs 2 0x61a59840))).map Grid.toRows)
private def box27686_31_gram860_run32 : Option (Grid 12) := box27686_31_gram860_run32Rows.map Grid.ofRows
private theorem box27686_31_gram860_run32_eq : (box27686_31_gram860_run0.bind (run row27686Orientation.signs 2 0x61a59840)) = box27686_31_gram860_run32 := by decide +kernel

private theorem box27686_31_gram860_run : box27686_31_gram856_right.bind (run row27686Orientation.signs 34 0x61a59840a67552732173a653765376329140321090a38493a9832173635287a1a940984032105273817321738073847153714031327087a375a3a0739143a37143717031) = box27686_31_gram860_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a59840a67552732173a653765376329140321090a38493a9832173635287a1a940984032105273817321738073847153714031327087a375a3a0739143a37143717031 box27686_31_gram860_run0_eq (box27686_31_gram860_run32_eq)

private def box27686_31_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram860_run32 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram860_left : Option (Grid 12) := box27686_31_gram860_leftRows.map Grid.ofRows
private theorem box27686_31_gram860_left_eq : splitChild? row27686Orientation.signs box27686_31_gram860_run32 0 0 1 7 (-80846566055899) false = box27686_31_gram860_left := by decide +kernel

private def box27686_31_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram860_run32 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram860_right : Option (Grid 12) := box27686_31_gram860_rightRows.map Grid.ofRows
private theorem box27686_31_gram860_right_eq : splitChild? row27686Orientation.signs box27686_31_gram860_run32 0 0 1 7 (-80846566055899) true = box27686_31_gram860_right := by decide +kernel

private def box27686_31_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram860_left.bind (run row27686Orientation.signs 32 0x86536382856263528261862186b996b861a596a3987385738273527381732173a65363526371537187419731862182703270a94086b961a5a67587a396a380a38493a98398738273527381732173a0738073a65391436352763275a19671a4718471a371637153714371973170313210))).map Grid.toRows)
private def box27686_31_gram861_run0 : Option (Grid 12) := box27686_31_gram861_run0Rows.map Grid.ofRows
private theorem box27686_31_gram861_run0_eq : (box27686_31_gram860_left.bind (run row27686Orientation.signs 32 0x86536382856263528261862186b996b861a596a3987385738273527381732173a65363526371537187419731862182703270a94086b961a5a67587a396a380a38493a98398738273527381732173a0738073a65391436352763275a19671a4718471a371637153714371973170313210)) = box27686_31_gram861_run0 := by decide +kernel

private def box27686_31_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram861_run0.bind (run row27686Orientation.signs 24 0x86536382856263528261862186b996b861a596a3987385738273527381732173a6536352637153718741973186218270))).map Grid.toRows)
private def box27686_31_gram861_run32 : Option (Grid 12) := box27686_31_gram861_run32Rows.map Grid.ofRows
private theorem box27686_31_gram861_run32_eq : (box27686_31_gram861_run0.bind (run row27686Orientation.signs 24 0x86536382856263528261862186b996b861a596a3987385738273527381732173a6536352637153718741973186218270)) = box27686_31_gram861_run32 := by decide +kernel

private theorem box27686_31_gram861_run : box27686_31_gram860_left.bind (run row27686Orientation.signs 56 0x86536382856263528261862186b996b861a596a3987385738273527381732173a65363526371537187419731862182703270a94086b961a5a67587a396a380a38493a98398738273527381732173a0738073a65391436352763275a19671a4718471a371637153714371973170313210) = box27686_31_gram861_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x86536382856263528261862186b996b861a596a3987385738273527381732173a65363526371537187419731862182703270a94086b961a5a67587a396a380a38493a98398738273527381732173a0738073a65391436352763275a19671a4718471a371637153714371973170313210 box27686_31_gram861_run0_eq (box27686_31_gram861_run32_eq)

def box27686_31_gram861 : Tree 12 := .close 56 0x86536382856263528261862186b996b861a596a3987385738273527381732173a65363526371537187419731862182703270a94086b961a5a67587a396a380a38493a98398738273527381732173a0738073a65391436352763275a19671a4718471a371637153714371973170313210
private theorem box27686_31_gram861_checked : box27686_31_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram860_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram861_run (by decide +kernel)

private def box27686_31_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram860_right.bind (run row27686Orientation.signs 31 0x98b696839873635286219740321086b996a398738273527381732173973140313270a67587a375a3a6539143635275a19671a37163715371437197317031))).map Grid.toRows)
private def box27686_31_gram862_run0 : Option (Grid 12) := box27686_31_gram862_run0Rows.map Grid.ofRows
private theorem box27686_31_gram862_run0_eq : (box27686_31_gram860_right.bind (run row27686Orientation.signs 31 0x98b696839873635286219740321086b996a398738273527381732173973140313270a67587a375a3a6539143635275a19671a37163715371437197317031)) = box27686_31_gram862_run0 := by decide +kernel

private theorem box27686_31_gram862_run : box27686_31_gram860_right.bind (run row27686Orientation.signs 31 0x98b696839873635286219740321086b996a398738273527381732173973140313270a67587a375a3a6539143635275a19671a37163715371437197317031) = box27686_31_gram862_run0 :=
  box27686_31_gram862_run0_eq

def box27686_31_gram862 : Tree 12 := .close 31 0x98b696839873635286219740321086b996a398738273527381732173973140313270a67587a375a3a6539143635275a19671a37163715371437197317031
private theorem box27686_31_gram862_checked : box27686_31_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram860_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram862_run (by decide +kernel)

def box27686_31_gram860 : Tree 12 := .split 34 0x61a59840a67552732173a653765376329140321090a38493a9832173635287a1a940984032105273817321738073847153714031327087a375a3a0739143a37143717031 1 7 (-80846566055899) box27686_31_gram861 box27686_31_gram862
private theorem box27686_31_gram860_checked : box27686_31_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram856_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram860_run box27686_31_gram860_left_eq box27686_31_gram860_right_eq box27686_31_gram861_checked box27686_31_gram862_checked

def box27686_31_gram856 : Tree 12 := .split 6 0x84a787a387a175a1a471a371 3 7 (-7054349415458) box27686_31_gram857 box27686_31_gram860
private theorem box27686_31_gram856_checked : box27686_31_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram855_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram856_run box27686_31_gram856_left_eq box27686_31_gram856_right_eq box27686_31_gram857_checked box27686_31_gram860_checked

private def box27686_31_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram855_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_31_gram863_run0 : Option (Grid 12) := box27686_31_gram863_run0Rows.map Grid.ofRows
private theorem box27686_31_gram863_run0_eq : (box27686_31_gram855_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_31_gram863_run0 := by decide +kernel

private theorem box27686_31_gram863_run : box27686_31_gram855_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_31_gram863_run0 :=
  box27686_31_gram863_run0_eq

private def box27686_31_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram863_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram863_left : Option (Grid 12) := box27686_31_gram863_leftRows.map Grid.ofRows
private theorem box27686_31_gram863_left_eq : splitChild? row27686Orientation.signs box27686_31_gram863_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram863_left := by decide +kernel

private def box27686_31_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram863_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram863_right : Option (Grid 12) := box27686_31_gram863_rightRows.map Grid.ofRows
private theorem box27686_31_gram863_right_eq : splitChild? row27686Orientation.signs box27686_31_gram863_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram863_right := by decide +kernel

private def box27686_31_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram863_left.bind (run row27686Orientation.signs 24 0xa940961061a590a3849381732173a6536352605287a1a940527350314031327087a375a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram864_run0 : Option (Grid 12) := box27686_31_gram864_run0Rows.map Grid.ofRows
private theorem box27686_31_gram864_run0_eq : (box27686_31_gram863_left.bind (run row27686Orientation.signs 24 0xa940961061a590a3849381732173a6536352605287a1a940527350314031327087a375a3a0739143a371537143717031)) = box27686_31_gram864_run0 := by decide +kernel

private theorem box27686_31_gram864_run : box27686_31_gram863_left.bind (run row27686Orientation.signs 24 0xa940961061a590a3849381732173a6536352605287a1a940527350314031327087a375a3a0739143a371537143717031) = box27686_31_gram864_run0 :=
  box27686_31_gram864_run0_eq

private def box27686_31_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram864_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram864_left : Option (Grid 12) := box27686_31_gram864_leftRows.map Grid.ofRows
private theorem box27686_31_gram864_left_eq : splitChild? row27686Orientation.signs box27686_31_gram864_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram864_left := by decide +kernel

private def box27686_31_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram864_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram864_right : Option (Grid 12) := box27686_31_gram864_rightRows.map Grid.ofRows
private theorem box27686_31_gram864_right_eq : splitChild? row27686Orientation.signs box27686_31_gram864_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram864_right := by decide +kernel

private def box27686_31_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram864_left.bind (run row27686Orientation.signs 32 0x9560961060a996b898b661a5a67590a3a6939873507395629652635260527632957150318621a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a163715371973140313270a9409840a67587a375a390a352738173a07380739143763275a1a4718471a3715371437170313210))).map Grid.toRows)
private def box27686_31_gram865_run0 : Option (Grid 12) := box27686_31_gram865_run0Rows.map Grid.ofRows
private theorem box27686_31_gram865_run0_eq : (box27686_31_gram864_left.bind (run row27686Orientation.signs 32 0x9560961060a996b898b661a5a67590a3a6939873507395629652635260527632957150318621a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a163715371973140313270a9409840a67587a375a390a352738173a07380739143763275a1a4718471a3715371437170313210)) = box27686_31_gram865_run0 := by decide +kernel

private def box27686_31_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram865_run0.bind (run row27686Orientation.signs 30 0x9560961060a996b898b661a5a67590a3a6939873507395629652635260527632957150318621a9409740914086b961a596a375a392a390a39873a273))).map Grid.toRows)
private def box27686_31_gram865_run32 : Option (Grid 12) := box27686_31_gram865_run32Rows.map Grid.ofRows
private theorem box27686_31_gram865_run32_eq : (box27686_31_gram865_run0.bind (run row27686Orientation.signs 30 0x9560961060a996b898b661a5a67590a3a6939873507395629652635260527632957150318621a9409740914086b961a596a375a392a390a39873a273)) = box27686_31_gram865_run32 := by decide +kernel

private theorem box27686_31_gram865_run : box27686_31_gram864_left.bind (run row27686Orientation.signs 62 0x9560961060a996b898b661a5a67590a3a6939873507395629652635260527632957150318621a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a163715371973140313270a9409840a67587a375a390a352738173a07380739143763275a1a4718471a3715371437170313210) = box27686_31_gram865_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x9560961060a996b898b661a5a67590a3a6939873507395629652635260527632957150318621a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a163715371973140313270a9409840a67587a375a390a352738173a07380739143763275a1a4718471a3715371437170313210 box27686_31_gram865_run0_eq (box27686_31_gram865_run32_eq)

def box27686_31_gram865 : Tree 12 := .close 62 0x9560961060a996b898b661a5a67590a3a6939873507395629652635260527632957150318621a9409740914086b961a596a375a392a390a39873a2738273527381732173a653635287a163715371973140313270a9409840a67587a375a390a352738173a07380739143763275a1a4718471a3715371437170313210
private theorem box27686_31_gram865_checked : box27686_31_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram864_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram865_run (by decide +kernel)

private def box27686_31_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram864_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a2735273a95397539562965263525371a9403210957496a375a392a3a273527321739543547163715371974140313270a940a67575a390a3a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram866_run0 : Option (Grid 12) := box27686_31_gram866_run0Rows.map Grid.ofRows
private theorem box27686_31_gram866_run0_eq : (box27686_31_gram864_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a2735273a95397539562965263525371a9403210957496a375a392a3a273527321739543547163715371974140313270a940a67575a390a3a0739143a471a371537143717031)) = box27686_31_gram866_run0 := by decide +kernel

private def box27686_31_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram866_run0.bind (run row27686Orientation.signs 8 0x529696a5957492a3a693a2735273a953))).map Grid.toRows)
private def box27686_31_gram866_run32 : Option (Grid 12) := box27686_31_gram866_run32Rows.map Grid.ofRows
private theorem box27686_31_gram866_run32_eq : (box27686_31_gram866_run0.bind (run row27686Orientation.signs 8 0x529696a5957492a3a693a2735273a953)) = box27686_31_gram866_run32 := by decide +kernel

private theorem box27686_31_gram866_run : box27686_31_gram864_right.bind (run row27686Orientation.signs 40 0x529696a5957492a3a693a2735273a95397539562965263525371a9403210957496a375a392a3a273527321739543547163715371974140313270a940a67575a390a3a0739143a471a371537143717031) = box27686_31_gram866_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x529696a5957492a3a693a2735273a95397539562965263525371a9403210957496a375a392a3a273527321739543547163715371974140313270a940a67575a390a3a0739143a471a371537143717031 box27686_31_gram866_run0_eq (box27686_31_gram866_run32_eq)

def box27686_31_gram866 : Tree 12 := .close 40 0x529696a5957492a3a693a2735273a95397539562965263525371a9403210957496a375a392a3a273527321739543547163715371974140313270a940a67575a390a3a0739143a471a371537143717031
private theorem box27686_31_gram866_checked : box27686_31_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram864_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram866_run (by decide +kernel)

def box27686_31_gram864 : Tree 12 := .split 24 0xa940961061a590a3849381732173a6536352605287a1a940527350314031327087a375a3a0739143a371537143717031 1 7 (-80846566055899) box27686_31_gram865 box27686_31_gram866
private theorem box27686_31_gram864_checked : box27686_31_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram863_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram864_run box27686_31_gram864_left_eq box27686_31_gram864_right_eq box27686_31_gram865_checked box27686_31_gram866_checked

private def box27686_31_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram863_right.bind (run row27686Orientation.signs 32 0x61a58493984091408493984090a38493a6537653635287a184716371a940984090a3849352738173a9409840807387a184714031327087a38493a0739143a37143717031))).map Grid.toRows)
private def box27686_31_gram867_run0 : Option (Grid 12) := box27686_31_gram867_run0Rows.map Grid.ofRows
private theorem box27686_31_gram867_run0_eq : (box27686_31_gram863_right.bind (run row27686Orientation.signs 32 0x61a58493984091408493984090a38493a6537653635287a184716371a940984090a3849352738173a9409840807387a184714031327087a38493a0739143a37143717031)) = box27686_31_gram867_run0 := by decide +kernel

private def box27686_31_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram867_run0.bind (run row27686Orientation.signs 2 0x61a58493))).map Grid.toRows)
private def box27686_31_gram867_run32 : Option (Grid 12) := box27686_31_gram867_run32Rows.map Grid.ofRows
private theorem box27686_31_gram867_run32_eq : (box27686_31_gram867_run0.bind (run row27686Orientation.signs 2 0x61a58493)) = box27686_31_gram867_run32 := by decide +kernel

private theorem box27686_31_gram867_run : box27686_31_gram863_right.bind (run row27686Orientation.signs 34 0x61a58493984091408493984090a38493a6537653635287a184716371a940984090a3849352738173a9409840807387a184714031327087a38493a0739143a37143717031) = box27686_31_gram867_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a58493984091408493984090a38493a6537653635287a184716371a940984090a3849352738173a9409840807387a184714031327087a38493a0739143a37143717031 box27686_31_gram867_run0_eq (box27686_31_gram867_run32_eq)

private def box27686_31_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram867_run32 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram867_left : Option (Grid 12) := box27686_31_gram867_leftRows.map Grid.ofRows
private theorem box27686_31_gram867_left_eq : splitChild? row27686Orientation.signs box27686_31_gram867_run32 0 0 1 7 (-80846566055899) false = box27686_31_gram867_left := by decide +kernel

private def box27686_31_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram867_run32 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram867_right : Option (Grid 12) := box27686_31_gram867_rightRows.map Grid.ofRows
private theorem box27686_31_gram867_right_eq : splitChild? row27686Orientation.signs box27686_31_gram867_run32 0 0 1 7 (-80846566055899) true = box27686_31_gram867_right := by decide +kernel

private def box27686_31_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram867_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598739673635276328621762163213270a940974086b961a596a375a390a398738273527381732173a65363526371537170519731503140313270a9409840a67587a375a390a35273a07350739143763275a19671a4718471a3715371437197317031))).map Grid.toRows)
private def box27686_31_gram868_run0 : Option (Grid 12) := box27686_31_gram868_run0Rows.map Grid.ofRows
private theorem box27686_31_gram868_run0_eq : (box27686_31_gram867_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598739673635276328621762163213270a940974086b961a596a375a390a398738273527381732173a65363526371537170519731503140313270a9409840a67587a375a390a35273a07350739143763275a19671a4718471a3715371437197317031)) = box27686_31_gram868_run0 := by decide +kernel

private def box27686_31_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram868_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a67598739673635276328621762163213270a940974086b961a596a375a390a398738273))).map Grid.toRows)
private def box27686_31_gram868_run32 : Option (Grid 12) := box27686_31_gram868_run32Rows.map Grid.ofRows
private theorem box27686_31_gram868_run32_eq : (box27686_31_gram868_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a67598739673635276328621762163213270a940974086b961a596a375a390a398738273)) = box27686_31_gram868_run32 := by decide +kernel

private theorem box27686_31_gram868_run : box27686_31_gram867_left.bind (run row27686Orientation.signs 53 0x63a996b898b6a67598739673635276328621762163213270a940974086b961a596a375a390a398738273527381732173a65363526371537170519731503140313270a9409840a67587a375a390a35273a07350739143763275a19671a4718471a3715371437197317031) = box27686_31_gram868_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63a996b898b6a67598739673635276328621762163213270a940974086b961a596a375a390a398738273527381732173a65363526371537170519731503140313270a9409840a67587a375a390a35273a07350739143763275a19671a4718471a3715371437197317031 box27686_31_gram868_run0_eq (box27686_31_gram868_run32_eq)

def box27686_31_gram868 : Tree 12 := .close 53 0x63a996b898b6a67598739673635276328621762163213270a940974086b961a596a375a390a398738273527381732173a65363526371537170519731503140313270a9409840a67587a375a390a35273a07350739143763275a19671a4718471a3715371437197317031
private theorem box27686_31_gram868_checked : box27686_31_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram867_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram868_run (by decide +kernel)

private def box27686_31_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram867_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a398739652635276328621a9409740321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a15471637153719741973140313270a9409840a67587a35273a0739143763275a19671a4718471a3715371437197317031))).map Grid.toRows)
private def box27686_31_gram869_run0 : Option (Grid 12) := box27686_31_gram869_run0Rows.map Grid.ofRows
private theorem box27686_31_gram869_run0_eq : (box27686_31_gram867_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a398739652635276328621a9409740321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a15471637153719741973140313270a9409840a67587a35273a0739143763275a19671a4718471a3715371437197317031)) = box27686_31_gram869_run0 := by decide +kernel

private def box27686_31_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram869_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a67575a398739652635276328621a9409740321086b961a5957496a392a390a39873a273))).map Grid.toRows)
private def box27686_31_gram869_run32 : Option (Grid 12) := box27686_31_gram869_run32Rows.map Grid.ofRows
private theorem box27686_31_gram869_run32_eq : (box27686_31_gram869_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a67575a398739652635276328621a9409740321086b961a5957496a392a390a39873a273)) = box27686_31_gram869_run32 := by decide +kernel

private theorem box27686_31_gram869_run : box27686_31_gram867_right.bind (run row27686Orientation.signs 53 0x63a996b898b6a67575a398739652635276328621a9409740321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a15471637153719741973140313270a9409840a67587a35273a0739143763275a19671a4718471a3715371437197317031) = box27686_31_gram869_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63a996b898b6a67575a398739652635276328621a9409740321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a15471637153719741973140313270a9409840a67587a35273a0739143763275a19671a4718471a3715371437197317031 box27686_31_gram869_run0_eq (box27686_31_gram869_run32_eq)

def box27686_31_gram869 : Tree 12 := .close 53 0x63a996b898b6a67575a398739652635276328621a9409740321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a15471637153719741973140313270a9409840a67587a35273a0739143763275a19671a4718471a3715371437197317031
private theorem box27686_31_gram869_checked : box27686_31_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram867_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram869_run (by decide +kernel)

def box27686_31_gram867 : Tree 12 := .split 34 0x61a58493984091408493984090a38493a6537653635287a184716371a940984090a3849352738173a9409840807387a184714031327087a38493a0739143a37143717031 1 7 (-80846566055899) box27686_31_gram868 box27686_31_gram869
private theorem box27686_31_gram867_checked : box27686_31_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram863_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram867_run box27686_31_gram867_left_eq box27686_31_gram867_right_eq box27686_31_gram868_checked box27686_31_gram869_checked

def box27686_31_gram863 : Tree 12 := .split 2 0x75a1a471 3 7 (-7054349415458) box27686_31_gram864 box27686_31_gram867
private theorem box27686_31_gram863_checked : box27686_31_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram855_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram863_run box27686_31_gram863_left_eq box27686_31_gram863_right_eq box27686_31_gram864_checked box27686_31_gram867_checked

def box27686_31_gram855 : Tree 12 := .split 8 0x6320605250315273327075a153717031 1 10 (130764448847996) box27686_31_gram856 box27686_31_gram863
theorem box27686_31_gram855_checked : box27686_31_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram839_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram855_run box27686_31_gram855_left_eq box27686_31_gram855_right_eq box27686_31_gram856_checked box27686_31_gram863_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
