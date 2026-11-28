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
private def box27686_31_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram808_left.bind (run row27686Orientation.signs 12 0x84939853954385714031327087a35471a371537143717031))).map Grid.toRows)
private def box27686_31_gram809_run0 : Option (Grid 12) := box27686_31_gram809_run0Rows.map Grid.ofRows
private theorem box27686_31_gram809_run0_eq : (box27686_31_gram808_left.bind (run row27686Orientation.signs 12 0x84939853954385714031327087a35471a371537143717031)) = box27686_31_gram809_run0 := by decide +kernel

private theorem box27686_31_gram809_run : box27686_31_gram808_left.bind (run row27686Orientation.signs 12 0x84939853954385714031327087a35471a371537143717031) = box27686_31_gram809_run0 :=
  box27686_31_gram809_run0_eq

private def box27686_31_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram809_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram809_left : Option (Grid 12) := box27686_31_gram809_leftRows.map Grid.ofRows
private theorem box27686_31_gram809_left_eq : splitChild? row27686Orientation.signs box27686_31_gram809_run0 0 0 1 10 (130764448847996) false = box27686_31_gram809_left := by decide +kernel

private def box27686_31_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram809_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram809_right : Option (Grid 12) := box27686_31_gram809_rightRows.map Grid.ofRows
private theorem box27686_31_gram809_right_eq : splitChild? row27686Orientation.signs box27686_31_gram809_run0 0 0 1 10 (130764448847996) true = box27686_31_gram809_right := by decide +kernel

private def box27686_31_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram809_left.bind (run row27686Orientation.signs 12 0x98405031632060528471537152738073507387a175a1a471))).map Grid.toRows)
private def box27686_31_gram810_run0 : Option (Grid 12) := box27686_31_gram810_run0Rows.map Grid.ofRows
private theorem box27686_31_gram810_run0_eq : (box27686_31_gram809_left.bind (run row27686Orientation.signs 12 0x98405031632060528471537152738073507387a175a1a471)) = box27686_31_gram810_run0 := by decide +kernel

private theorem box27686_31_gram810_run : box27686_31_gram809_left.bind (run row27686Orientation.signs 12 0x98405031632060528471537152738073507387a175a1a471) = box27686_31_gram810_run0 :=
  box27686_31_gram810_run0_eq

private def box27686_31_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram810_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram810_left : Option (Grid 12) := box27686_31_gram810_leftRows.map Grid.ofRows
private theorem box27686_31_gram810_left_eq : splitChild? row27686Orientation.signs box27686_31_gram810_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram810_left := by decide +kernel

private def box27686_31_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram810_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram810_right : Option (Grid 12) := box27686_31_gram810_rightRows.map Grid.ofRows
private theorem box27686_31_gram810_right_eq : splitChild? row27686Orientation.signs box27686_31_gram810_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram810_right := by decide +kernel

private def box27686_31_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram810_left.bind (run row27686Orientation.signs 24 0x849360527632a94098408493a9835273807363528471503140313270984087a384935273a073a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram811_run0 : Option (Grid 12) := box27686_31_gram811_run0Rows.map Grid.ofRows
private theorem box27686_31_gram811_run0_eq : (box27686_31_gram810_left.bind (run row27686Orientation.signs 24 0x849360527632a94098408493a9835273807363528471503140313270984087a384935273a073a3715371437170313270)) = box27686_31_gram811_run0 := by decide +kernel

private theorem box27686_31_gram811_run : box27686_31_gram810_left.bind (run row27686Orientation.signs 24 0x849360527632a94098408493a9835273807363528471503140313270984087a384935273a073a3715371437170313270) = box27686_31_gram811_run0 :=
  box27686_31_gram811_run0_eq

private def box27686_31_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram811_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram811_left : Option (Grid 12) := box27686_31_gram811_leftRows.map Grid.ofRows
private theorem box27686_31_gram811_left_eq : splitChild? row27686Orientation.signs box27686_31_gram811_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram811_left := by decide +kernel

private def box27686_31_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram811_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram811_right : Option (Grid 12) := box27686_31_gram811_rightRows.map Grid.ofRows
private theorem box27686_31_gram811_right_eq : splitChild? row27686Orientation.signs box27686_31_gram811_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram811_right := by decide +kernel

private def box27686_31_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram811_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a582a398739673a2738273527381732173a65376926352763253718741862192a0967082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a6537653635275a1a471a37163715371437187417031))).map Grid.toRows)
private def box27686_31_gram812_run0 : Option (Grid 12) := box27686_31_gram812_run0Rows.map Grid.ofRows
private theorem box27686_31_gram812_run0_eq : (box27686_31_gram811_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a582a398739673a2738273527381732173a65376926352763253718741862192a0967082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a6537653635275a1a471a37163715371437187417031)) = box27686_31_gram812_run0 := by decide +kernel

private def box27686_31_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram812_run0.bind (run row27686Orientation.signs 21 0x21656182826186b996b861a582a398739673a2738273527381732173a653769263527632537187418621))).map Grid.toRows)
private def box27686_31_gram812_run32 : Option (Grid 12) := box27686_31_gram812_run32Rows.map Grid.ofRows
private theorem box27686_31_gram812_run32_eq : (box27686_31_gram812_run0.bind (run row27686Orientation.signs 21 0x21656182826186b996b861a582a398739673a2738273527381732173a653769263527632537187418621)) = box27686_31_gram812_run32 := by decide +kernel

private theorem box27686_31_gram812_run : box27686_31_gram811_left.bind (run row27686Orientation.signs 53 0x21656182826186b996b861a582a398739673a2738273527381732173a65376926352763253718741862192a0967082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a6537653635275a1a471a37163715371437187417031) = box27686_31_gram812_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x21656182826186b996b861a582a398739673a2738273527381732173a65376926352763253718741862192a0967082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a6537653635275a1a471a37163715371437187417031 box27686_31_gram812_run0_eq (box27686_31_gram812_run32_eq)

def box27686_31_gram812 : Tree 12 := .close 53 0x21656182826186b996b861a582a398739673a2738273527381732173a65376926352763253718741862192a0967082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a6537653635275a1a471a37163715371437187417031
private theorem box27686_31_gram812_checked : box27686_31_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram811_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram812_run (by decide +kernel)

private def box27686_31_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram811_right.bind (run row27686Orientation.signs 32 0x98b6968363528621632186b961a596a398738273527381732173a653635296a13270a940974061a5a67597a387a3a9835273a073a6539143a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram813_run0 : Option (Grid 12) := box27686_31_gram813_run0Rows.map Grid.ofRows
private theorem box27686_31_gram813_run0_eq : (box27686_31_gram811_right.bind (run row27686Orientation.signs 32 0x98b6968363528621632186b961a596a398738273527381732173a653635296a13270a940974061a5a67597a387a3a9835273a073a6539143a471a3716371537143717031)) = box27686_31_gram813_run0 := by decide +kernel

private def box27686_31_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram813_run0.bind (run row27686Orientation.signs 2 0x98b69683))).map Grid.toRows)
private def box27686_31_gram813_run32 : Option (Grid 12) := box27686_31_gram813_run32Rows.map Grid.ofRows
private theorem box27686_31_gram813_run32_eq : (box27686_31_gram813_run0.bind (run row27686Orientation.signs 2 0x98b69683)) = box27686_31_gram813_run32 := by decide +kernel

private theorem box27686_31_gram813_run : box27686_31_gram811_right.bind (run row27686Orientation.signs 34 0x98b6968363528621632186b961a596a398738273527381732173a653635296a13270a940974061a5a67597a387a3a9835273a073a6539143a471a3716371537143717031) = box27686_31_gram813_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b6968363528621632186b961a596a398738273527381732173a653635296a13270a940974061a5a67597a387a3a9835273a073a6539143a471a3716371537143717031 box27686_31_gram813_run0_eq (box27686_31_gram813_run32_eq)

def box27686_31_gram813 : Tree 12 := .close 34 0x98b6968363528621632186b961a596a398738273527381732173a653635296a13270a940974061a5a67597a387a3a9835273a073a6539143a471a3716371537143717031
private theorem box27686_31_gram813_checked : box27686_31_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram811_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram813_run (by decide +kernel)

def box27686_31_gram811 : Tree 12 := .split 24 0x849360527632a94098408493a9835273807363528471503140313270984087a384935273a073a3715371437170313270 1 7 (-92051113150989) box27686_31_gram812 box27686_31_gram813
private theorem box27686_31_gram811_checked : box27686_31_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram810_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram811_run box27686_31_gram811_left_eq box27686_31_gram811_right_eq box27686_31_gram812_checked box27686_31_gram813_checked

private def box27686_31_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram810_right.bind (run row27686Orientation.signs 20 0x7653605276329840849352738073635284713270a940984087a3a9835273a0738073a37170313270))).map Grid.toRows)
private def box27686_31_gram814_run0 : Option (Grid 12) := box27686_31_gram814_run0Rows.map Grid.ofRows
private theorem box27686_31_gram814_run0_eq : (box27686_31_gram810_right.bind (run row27686Orientation.signs 20 0x7653605276329840849352738073635284713270a940984087a3a9835273a0738073a37170313270)) = box27686_31_gram814_run0 := by decide +kernel

private theorem box27686_31_gram814_run : box27686_31_gram810_right.bind (run row27686Orientation.signs 20 0x7653605276329840849352738073635284713270a940984087a3a9835273a0738073a37170313270) = box27686_31_gram814_run0 :=
  box27686_31_gram814_run0_eq

private def box27686_31_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram814_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram814_left : Option (Grid 12) := box27686_31_gram814_leftRows.map Grid.ofRows
private theorem box27686_31_gram814_left_eq : splitChild? row27686Orientation.signs box27686_31_gram814_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram814_left := by decide +kernel

private def box27686_31_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram814_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram814_right : Option (Grid 12) := box27686_31_gram814_rightRows.map Grid.ofRows
private theorem box27686_31_gram814_right_eq : splitChild? row27686Orientation.signs box27686_31_gram814_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram814_right := by decide +kernel

private def box27686_31_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram814_left.bind (run row27686Orientation.signs 32 0x81626152826186b996b8529698a392a3987396739573827352738173217376926352862192a0967082703270a940974061a597a387a392a390a380a3a983a273827352732173a073a65376536072635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_31_gram815_run0 : Option (Grid 12) := box27686_31_gram815_run0Rows.map Grid.ofRows
private theorem box27686_31_gram815_run0_eq : (box27686_31_gram814_left.bind (run row27686Orientation.signs 32 0x81626152826186b996b8529698a392a3987396739573827352738173217376926352862192a0967082703270a940974061a597a387a392a390a380a3a983a273827352732173a073a65376536072635275a1a471a371637153717031)) = box27686_31_gram815_run0 := by decide +kernel

private def box27686_31_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram815_run0.bind (run row27686Orientation.signs 14 0x81626152826186b996b8529698a392a3987396739573827352738173))).map Grid.toRows)
private def box27686_31_gram815_run32 : Option (Grid 12) := box27686_31_gram815_run32Rows.map Grid.ofRows
private theorem box27686_31_gram815_run32_eq : (box27686_31_gram815_run0.bind (run row27686Orientation.signs 14 0x81626152826186b996b8529698a392a3987396739573827352738173)) = box27686_31_gram815_run32 := by decide +kernel

private theorem box27686_31_gram815_run : box27686_31_gram814_left.bind (run row27686Orientation.signs 46 0x81626152826186b996b8529698a392a3987396739573827352738173217376926352862192a0967082703270a940974061a597a387a392a390a380a3a983a273827352732173a073a65376536072635275a1a471a371637153717031) = box27686_31_gram815_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x81626152826186b996b8529698a392a3987396739573827352738173217376926352862192a0967082703270a940974061a597a387a392a390a380a3a983a273827352732173a073a65376536072635275a1a471a371637153717031 box27686_31_gram815_run0_eq (box27686_31_gram815_run32_eq)

def box27686_31_gram815 : Tree 12 := .close 46 0x81626152826186b996b8529698a392a3987396739573827352738173217376926352862192a0967082703270a940974061a597a387a392a390a380a3a983a273827352732173a073a65376536072635275a1a471a371637153717031
private theorem box27686_31_gram815_checked : box27686_31_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram814_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram815_run (by decide +kernel)

private def box27686_31_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram814_right.bind (run row27686Orientation.signs 26 0x98b696836352862186b961a596a398738273527381732173a6536352967032709740a67597a387a390a3a98375a1a37163717031))).map Grid.toRows)
private def box27686_31_gram816_run0 : Option (Grid 12) := box27686_31_gram816_run0Rows.map Grid.ofRows
private theorem box27686_31_gram816_run0_eq : (box27686_31_gram814_right.bind (run row27686Orientation.signs 26 0x98b696836352862186b961a596a398738273527381732173a6536352967032709740a67597a387a390a3a98375a1a37163717031)) = box27686_31_gram816_run0 := by decide +kernel

private theorem box27686_31_gram816_run : box27686_31_gram814_right.bind (run row27686Orientation.signs 26 0x98b696836352862186b961a596a398738273527381732173a6536352967032709740a67597a387a390a3a98375a1a37163717031) = box27686_31_gram816_run0 :=
  box27686_31_gram816_run0_eq

def box27686_31_gram816 : Tree 12 := .close 26 0x98b696836352862186b961a596a398738273527381732173a6536352967032709740a67597a387a390a3a98375a1a37163717031
private theorem box27686_31_gram816_checked : box27686_31_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram814_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram816_run (by decide +kernel)

def box27686_31_gram814 : Tree 12 := .split 20 0x7653605276329840849352738073635284713270a940984087a3a9835273a0738073a37170313270 1 7 (-92051113150989) box27686_31_gram815 box27686_31_gram816
private theorem box27686_31_gram814_checked : box27686_31_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram810_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram814_run box27686_31_gram814_left_eq box27686_31_gram814_right_eq box27686_31_gram815_checked box27686_31_gram816_checked

def box27686_31_gram810 : Tree 12 := .split 12 0x98405031632060528471537152738073507387a175a1a471 3 7 (-18770738986534) box27686_31_gram811 box27686_31_gram814
private theorem box27686_31_gram810_checked : box27686_31_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram809_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram810_run box27686_31_gram810_left_eq box27686_31_gram810_right_eq box27686_31_gram811_checked box27686_31_gram814_checked

private def box27686_31_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram809_right.bind (run row27686Orientation.signs 7 0x632064a560525041527375a1a471))).map Grid.toRows)
private def box27686_31_gram817_run0 : Option (Grid 12) := box27686_31_gram817_run0Rows.map Grid.ofRows
private theorem box27686_31_gram817_run0_eq : (box27686_31_gram809_right.bind (run row27686Orientation.signs 7 0x632064a560525041527375a1a471)) = box27686_31_gram817_run0 := by decide +kernel

private theorem box27686_31_gram817_run : box27686_31_gram809_right.bind (run row27686Orientation.signs 7 0x632064a560525041527375a1a471) = box27686_31_gram817_run0 :=
  box27686_31_gram817_run0_eq

private def box27686_31_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram817_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram817_left : Option (Grid 12) := box27686_31_gram817_leftRows.map Grid.ofRows
private theorem box27686_31_gram817_left_eq : splitChild? row27686Orientation.signs box27686_31_gram817_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram817_left := by decide +kernel

private def box27686_31_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram817_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram817_right : Option (Grid 12) := box27686_31_gram817_rightRows.map Grid.ofRows
private theorem box27686_31_gram817_right_eq : splitChild? row27686Orientation.signs box27686_31_gram817_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram817_right := by decide +kernel

private def box27686_31_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram817_left.bind (run row27686Orientation.signs 20 0xa9407632635260529840527380738471a04150314031327087a375a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram818_run0 : Option (Grid 12) := box27686_31_gram818_run0Rows.map Grid.ofRows
private theorem box27686_31_gram818_run0_eq : (box27686_31_gram817_left.bind (run row27686Orientation.signs 20 0xa9407632635260529840527380738471a04150314031327087a375a3a0739143a371537143717031)) = box27686_31_gram818_run0 := by decide +kernel

private theorem box27686_31_gram818_run : box27686_31_gram817_left.bind (run row27686Orientation.signs 20 0xa9407632635260529840527380738471a04150314031327087a375a3a0739143a371537143717031) = box27686_31_gram818_run0 :=
  box27686_31_gram818_run0_eq

private def box27686_31_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram818_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram818_left : Option (Grid 12) := box27686_31_gram818_leftRows.map Grid.ofRows
private theorem box27686_31_gram818_left_eq : splitChild? row27686Orientation.signs box27686_31_gram818_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram818_left := by decide +kernel

private def box27686_31_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram818_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram818_right : Option (Grid 12) := box27686_31_gram818_rightRows.map Grid.ofRows
private theorem box27686_31_gram818_right_eq : splitChild? row27686Orientation.signs box27686_31_gram818_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram818_right := by decide +kernel

private def box27686_31_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram818_left.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b661a5a67590a39873967391735073a653765363526052763250318621a940974086b9529661a596a375a392a390a398739573a2738273527381732173a6536352547153719741a041403196703270a9409740a67587a375a390a35273a07376539143635275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_31_gram819_run0 : Option (Grid 12) := box27686_31_gram819_run0Rows.map Grid.ofRows
private theorem box27686_31_gram819_run0_eq : (box27686_31_gram818_left.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b661a5a67590a39873967391735073a653765363526052763250318621a940974086b9529661a596a375a392a390a398739573a2738273527381732173a6536352547153719741a041403196703270a9409740a67587a375a390a35273a07376539143635275a1a471a37163715371437197317031)) = box27686_31_gram819_run0 := by decide +kernel

private def box27686_31_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram819_run0.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b661a5a67590a39873967391735073a653765363526052763250318621a940974086b9529661a596a375a392a390a398739573a273))).map Grid.toRows)
private def box27686_31_gram819_run32 : Option (Grid 12) := box27686_31_gram819_run32Rows.map Grid.ofRows
private theorem box27686_31_gram819_run32_eq : (box27686_31_gram819_run0.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b661a5a67590a39873967391735073a653765363526052763250318621a940974086b9529661a596a375a392a390a398739573a273)) = box27686_31_gram819_run32 := by decide +kernel

private def box27686_31_gram819_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram819_run32.bind (run row27686Orientation.signs 2 0x64316490))).map Grid.toRows)
private def box27686_31_gram819_run64 : Option (Grid 12) := box27686_31_gram819_run64Rows.map Grid.ofRows
private theorem box27686_31_gram819_run64_eq : (box27686_31_gram819_run32.bind (run row27686Orientation.signs 2 0x64316490)) = box27686_31_gram819_run64 := by decide +kernel

private theorem box27686_31_gram819_run : box27686_31_gram818_left.bind (run row27686Orientation.signs 66 0x643164906190645063a960a996b898b661a5a67590a39873967391735073a653765363526052763250318621a940974086b9529661a596a375a392a390a398739573a2738273527381732173a6536352547153719741a041403196703270a9409740a67587a375a390a35273a07376539143635275a1a471a37163715371437197317031) = box27686_31_gram819_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x643164906190645063a960a996b898b661a5a67590a39873967391735073a653765363526052763250318621a940974086b9529661a596a375a392a390a398739573a2738273527381732173a6536352547153719741a041403196703270a9409740a67587a375a390a35273a07376539143635275a1a471a37163715371437197317031 box27686_31_gram819_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x643164906190645063a960a996b898b661a5a67590a39873967391735073a653765363526052763250318621a940974086b9529661a596a375a392a390a398739573a273 box27686_31_gram819_run32_eq (box27686_31_gram819_run64_eq))

def box27686_31_gram819 : Tree 12 := .close 66 0x643164906190645063a960a996b898b661a5a67590a39873967391735073a653765363526052763250318621a940974086b9529661a596a375a392a390a398739573a2738273527381732173a6536352547153719741a041403196703270a9409740a67587a375a390a35273a07376539143635275a1a471a37163715371437197317031
private theorem box27686_31_gram819_checked : box27686_31_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram818_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram819_run (by decide +kernel)

private def box27686_31_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram818_right.bind (run row27686Orientation.signs 32 0x219696a561a5a9659265957496a3a693a9539753a6539562965263525471529696a392a39573a27352732173635296713270a9409740954061a5a67590a35273a0735073a6537653914375a1a4715471a37163715371437197317031))).map Grid.toRows)
private def box27686_31_gram820_run0 : Option (Grid 12) := box27686_31_gram820_run0Rows.map Grid.ofRows
private theorem box27686_31_gram820_run0_eq : (box27686_31_gram818_right.bind (run row27686Orientation.signs 32 0x219696a561a5a9659265957496a3a693a9539753a6539562965263525471529696a392a39573a27352732173635296713270a9409740954061a5a67590a35273a0735073a6537653914375a1a4715471a37163715371437197317031)) = box27686_31_gram820_run0 := by decide +kernel

private def box27686_31_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram820_run0.bind (run row27686Orientation.signs 14 0x219696a561a5a9659265957496a3a693a9539753a653956296526352))).map Grid.toRows)
private def box27686_31_gram820_run32 : Option (Grid 12) := box27686_31_gram820_run32Rows.map Grid.ofRows
private theorem box27686_31_gram820_run32_eq : (box27686_31_gram820_run0.bind (run row27686Orientation.signs 14 0x219696a561a5a9659265957496a3a693a9539753a653956296526352)) = box27686_31_gram820_run32 := by decide +kernel

private theorem box27686_31_gram820_run : box27686_31_gram818_right.bind (run row27686Orientation.signs 46 0x219696a561a5a9659265957496a3a693a9539753a6539562965263525471529696a392a39573a27352732173635296713270a9409740954061a5a67590a35273a0735073a6537653914375a1a4715471a37163715371437197317031) = box27686_31_gram820_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x219696a561a5a9659265957496a3a693a9539753a6539562965263525471529696a392a39573a27352732173635296713270a9409740954061a5a67590a35273a0735073a6537653914375a1a4715471a37163715371437197317031 box27686_31_gram820_run0_eq (box27686_31_gram820_run32_eq)

def box27686_31_gram820 : Tree 12 := .close 46 0x219696a561a5a9659265957496a3a693a9539753a6539562965263525471529696a392a39573a27352732173635296713270a9409740954061a5a67590a35273a0735073a6537653914375a1a4715471a37163715371437197317031
private theorem box27686_31_gram820_checked : box27686_31_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram818_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram820_run (by decide +kernel)

def box27686_31_gram818 : Tree 12 := .split 20 0xa9407632635260529840527380738471a04150314031327087a375a3a0739143a371537143717031 1 7 (-92051113150989) box27686_31_gram819 box27686_31_gram820
private theorem box27686_31_gram818_checked : box27686_31_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram817_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram818_run box27686_31_gram818_left_eq box27686_31_gram818_right_eq box27686_31_gram819_checked box27686_31_gram820_checked

private def box27686_31_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram817_right.bind (run row27686Orientation.signs 9 0x984097a380738471a94087a3a073a3713270))).map Grid.toRows)
private def box27686_31_gram821_run0 : Option (Grid 12) := box27686_31_gram821_run0Rows.map Grid.ofRows
private theorem box27686_31_gram821_run0_eq : (box27686_31_gram817_right.bind (run row27686Orientation.signs 9 0x984097a380738471a94087a3a073a3713270)) = box27686_31_gram821_run0 := by decide +kernel

private theorem box27686_31_gram821_run : box27686_31_gram817_right.bind (run row27686Orientation.signs 9 0x984097a380738471a94087a3a073a3713270) = box27686_31_gram821_run0 :=
  box27686_31_gram821_run0_eq

private def box27686_31_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram821_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram821_left : Option (Grid 12) := box27686_31_gram821_leftRows.map Grid.ofRows
private theorem box27686_31_gram821_left_eq : splitChild? row27686Orientation.signs box27686_31_gram821_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram821_left := by decide +kernel

private def box27686_31_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram821_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram821_right : Option (Grid 12) := box27686_31_gram821_rightRows.map Grid.ofRows
private theorem box27686_31_gram821_right_eq : splitChild? row27686Orientation.signs box27686_31_gram821_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram821_right := by decide +kernel

private def box27686_31_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram821_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a6938573956296526352a94086b9529692a390a387939873967395737653635276329621632192a0a9409740961061a5a27352732173a653607263526052537150314031327087a375a390a3a9835273a0737653914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram822_run0 : Option (Grid 12) := box27686_31_gram822_run0Rows.map Grid.ofRows
private theorem box27686_31_gram822_run0_eq : (box27686_31_gram821_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a6938573956296526352a94086b9529692a390a387939873967395737653635276329621632192a0a9409740961061a5a27352732173a653607263526052537150314031327087a375a390a3a9835273a0737653914375a1a471a3716371537143717031)) = box27686_31_gram822_run0 := by decide +kernel

private def box27686_31_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram822_run0.bind (run row27686Orientation.signs 21 0x98b696a586a5a6938573956296526352a94086b9529692a390a387939873967395737653635276329621))).map Grid.toRows)
private def box27686_31_gram822_run32 : Option (Grid 12) := box27686_31_gram822_run32Rows.map Grid.ofRows
private theorem box27686_31_gram822_run32_eq : (box27686_31_gram822_run0.bind (run row27686Orientation.signs 21 0x98b696a586a5a6938573956296526352a94086b9529692a390a387939873967395737653635276329621)) = box27686_31_gram822_run32 := by decide +kernel

private theorem box27686_31_gram822_run : box27686_31_gram821_left.bind (run row27686Orientation.signs 53 0x98b696a586a5a6938573956296526352a94086b9529692a390a387939873967395737653635276329621632192a0a9409740961061a5a27352732173a653607263526052537150314031327087a375a390a3a9835273a0737653914375a1a471a3716371537143717031) = box27686_31_gram822_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b696a586a5a6938573956296526352a94086b9529692a390a387939873967395737653635276329621632192a0a9409740961061a5a27352732173a653607263526052537150314031327087a375a390a3a9835273a0737653914375a1a471a3716371537143717031 box27686_31_gram822_run0_eq (box27686_31_gram822_run32_eq)

def box27686_31_gram822 : Tree 12 := .close 53 0x98b696a586a5a6938573956296526352a94086b9529692a390a387939873967395737653635276329621632192a0a9409740961061a5a27352732173a653607263526052537150314031327087a375a390a3a9835273a0737653914375a1a471a3716371537143717031
private theorem box27686_31_gram822_checked : box27686_31_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram821_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram822_run (by decide +kernel)

private def box27686_31_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram821_right.bind (run row27686Orientation.signs 32 0x9265957492a3a953975395629652529692a396739573a273765363527632962163213270a94097409540961061a592a390a3a27352732173a0735073a65363526052547153717051503140313270a9405273a0735073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram823_run0 : Option (Grid 12) := box27686_31_gram823_run0Rows.map Grid.ofRows
private theorem box27686_31_gram823_run0_eq : (box27686_31_gram821_right.bind (run row27686Orientation.signs 32 0x9265957492a3a953975395629652529692a396739573a273765363527632962163213270a94097409540961061a592a390a3a27352732173a0735073a65363526052547153717051503140313270a9405273a0735073914375a1a471a371537143717031)) = box27686_31_gram823_run0 := by decide +kernel

private def box27686_31_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram823_run0.bind (run row27686Orientation.signs 18 0x9265957492a3a953975395629652529692a396739573a273765363527632962163213270))).map Grid.toRows)
private def box27686_31_gram823_run32 : Option (Grid 12) := box27686_31_gram823_run32Rows.map Grid.ofRows
private theorem box27686_31_gram823_run32_eq : (box27686_31_gram823_run0.bind (run row27686Orientation.signs 18 0x9265957492a3a953975395629652529692a396739573a273765363527632962163213270)) = box27686_31_gram823_run32 := by decide +kernel

private theorem box27686_31_gram823_run : box27686_31_gram821_right.bind (run row27686Orientation.signs 50 0x9265957492a3a953975395629652529692a396739573a273765363527632962163213270a94097409540961061a592a390a3a27352732173a0735073a65363526052547153717051503140313270a9405273a0735073914375a1a471a371537143717031) = box27686_31_gram823_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x9265957492a3a953975395629652529692a396739573a273765363527632962163213270a94097409540961061a592a390a3a27352732173a0735073a65363526052547153717051503140313270a9405273a0735073914375a1a471a371537143717031 box27686_31_gram823_run0_eq (box27686_31_gram823_run32_eq)

def box27686_31_gram823 : Tree 12 := .close 50 0x9265957492a3a953975395629652529692a396739573a273765363527632962163213270a94097409540961061a592a390a3a27352732173a0735073a65363526052547153717051503140313270a9405273a0735073914375a1a471a371537143717031
private theorem box27686_31_gram823_checked : box27686_31_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram821_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram823_run (by decide +kernel)

def box27686_31_gram821 : Tree 12 := .split 9 0x984097a380738471a94087a3a073a3713270 1 7 (-92051113150989) box27686_31_gram822 box27686_31_gram823
private theorem box27686_31_gram821_checked : box27686_31_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram817_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram821_run box27686_31_gram821_left_eq box27686_31_gram821_right_eq box27686_31_gram822_checked box27686_31_gram823_checked

def box27686_31_gram817 : Tree 12 := .split 7 0x632064a560525041527375a1a471 3 7 (-18770738986534) box27686_31_gram818 box27686_31_gram821
private theorem box27686_31_gram817_checked : box27686_31_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram809_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram817_run box27686_31_gram817_left_eq box27686_31_gram817_right_eq box27686_31_gram818_checked box27686_31_gram821_checked

def box27686_31_gram809 : Tree 12 := .split 12 0x84939853954385714031327087a35471a371537143717031 1 10 (130764448847996) box27686_31_gram810 box27686_31_gram817
theorem box27686_31_gram809_checked : box27686_31_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram808_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram809_run box27686_31_gram809_left_eq box27686_31_gram809_right_eq box27686_31_gram810_checked box27686_31_gram817_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
