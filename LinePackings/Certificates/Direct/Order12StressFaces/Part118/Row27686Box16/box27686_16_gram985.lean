module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram969_right.bind (run row27686Orientation.signs 2 0xa34175a1))).map Grid.toRows)
private def box27686_16_gram985_run0 : Option (Grid 12) := box27686_16_gram985_run0Rows.map Grid.ofRows
private theorem box27686_16_gram985_run0_eq : (box27686_16_gram969_right.bind (run row27686Orientation.signs 2 0xa34175a1)) = box27686_16_gram985_run0 := by decide +kernel

private theorem box27686_16_gram985_run : box27686_16_gram969_right.bind (run row27686Orientation.signs 2 0xa34175a1) = box27686_16_gram985_run0 :=
  box27686_16_gram985_run0_eq

private def box27686_16_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram985_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram985_left : Option (Grid 12) := box27686_16_gram985_leftRows.map Grid.ofRows
private theorem box27686_16_gram985_left_eq : splitChild? row27686Orientation.signs box27686_16_gram985_run0 0 0 3 7 (27866141072741) false = box27686_16_gram985_left := by decide +kernel

private def box27686_16_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram985_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram985_right : Option (Grid 12) := box27686_16_gram985_rightRows.map Grid.ofRows
private theorem box27686_16_gram985_right_eq : splitChild? row27686Orientation.signs box27686_16_gram985_run0 0 0 3 7 (27866141072741) true = box27686_16_gram985_right := by decide +kernel

private def box27686_16_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram985_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_16_gram986_run0 : Option (Grid 12) := box27686_16_gram986_run0Rows.map Grid.ofRows
private theorem box27686_16_gram986_run0_eq : (box27686_16_gram985_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_16_gram986_run0 := by decide +kernel

private theorem box27686_16_gram986_run : box27686_16_gram985_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_16_gram986_run0 :=
  box27686_16_gram986_run0_eq

private def box27686_16_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram986_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram986_left : Option (Grid 12) := box27686_16_gram986_leftRows.map Grid.ofRows
private theorem box27686_16_gram986_left_eq : splitChild? row27686Orientation.signs box27686_16_gram986_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram986_left := by decide +kernel

private def box27686_16_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram986_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram986_right : Option (Grid 12) := box27686_16_gram986_rightRows.map Grid.ofRows
private theorem box27686_16_gram986_right_eq : splitChild? row27686Orientation.signs box27686_16_gram986_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram986_right := by decide +kernel

private def box27686_16_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram986_left.bind (run row27686Orientation.signs 19 0x84939840849384a787a350736372a3419731503140313270981080739143a471537143717031))).map Grid.toRows)
private def box27686_16_gram987_run0 : Option (Grid 12) := box27686_16_gram987_run0Rows.map Grid.ofRows
private theorem box27686_16_gram987_run0_eq : (box27686_16_gram986_left.bind (run row27686Orientation.signs 19 0x84939840849384a787a350736372a3419731503140313270981080739143a471537143717031)) = box27686_16_gram987_run0 := by decide +kernel

private theorem box27686_16_gram987_run : box27686_16_gram986_left.bind (run row27686Orientation.signs 19 0x84939840849384a787a350736372a3419731503140313270981080739143a471537143717031) = box27686_16_gram987_run0 :=
  box27686_16_gram987_run0_eq

private def box27686_16_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram987_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram987_left : Option (Grid 12) := box27686_16_gram987_leftRows.map Grid.ofRows
private theorem box27686_16_gram987_left_eq : splitChild? row27686Orientation.signs box27686_16_gram987_run0 0 0 1 10 (149210258988269) false = box27686_16_gram987_left := by decide +kernel

private def box27686_16_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram987_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram987_right : Option (Grid 12) := box27686_16_gram987_rightRows.map Grid.ofRows
private theorem box27686_16_gram987_right_eq : splitChild? row27686Orientation.signs box27686_16_gram987_run0 0 0 1 10 (149210258988269) true = box27686_16_gram987_right := by decide +kernel

private def box27686_16_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram987_left.bind (run row27686Orientation.signs 11 0x984097408471a341a94084a7a073807375a1a471a051))).map Grid.toRows)
private def box27686_16_gram988_run0 : Option (Grid 12) := box27686_16_gram988_run0Rows.map Grid.ofRows
private theorem box27686_16_gram988_run0_eq : (box27686_16_gram987_left.bind (run row27686Orientation.signs 11 0x984097408471a341a94084a7a073807375a1a471a051)) = box27686_16_gram988_run0 := by decide +kernel

private theorem box27686_16_gram988_run : box27686_16_gram987_left.bind (run row27686Orientation.signs 11 0x984097408471a341a94084a7a073807375a1a471a051) = box27686_16_gram988_run0 :=
  box27686_16_gram988_run0_eq

private def box27686_16_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram988_run0 0 0 3 7 (21897409496918) false).map Grid.toRows)
private def box27686_16_gram988_left : Option (Grid 12) := box27686_16_gram988_leftRows.map Grid.ofRows
private theorem box27686_16_gram988_left_eq : splitChild? row27686Orientation.signs box27686_16_gram988_run0 0 0 3 7 (21897409496918) false = box27686_16_gram988_left := by decide +kernel

private def box27686_16_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram988_run0 0 0 3 7 (21897409496918) true).map Grid.toRows)
private def box27686_16_gram988_right : Option (Grid 12) := box27686_16_gram988_rightRows.map Grid.ofRows
private theorem box27686_16_gram988_right_eq : splitChild? row27686Orientation.signs box27686_16_gram988_run0 0 0 3 7 (21897409496918) true = box27686_16_gram988_right := by decide +kernel

private def box27686_16_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram988_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a59873956296719571a621862192a0a9409740914061a587a392a390a3a983a2738273527381732173a073a65376926352a34140313270a94097a387a392a390a38793a983a2735273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram989_run0 : Option (Grid 12) := box27686_16_gram989_run0Rows.map Grid.ofRows
private theorem box27686_16_gram989_run0_eq : (box27686_16_gram988_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a59873956296719571a621862192a0a9409740914061a587a392a390a3a983a2738273527381732173a073a65376926352a34140313270a94097a387a392a390a38793a983a2735273a0739143a3715371437170313270)) = box27686_16_gram989_run0 := by decide +kernel

private def box27686_16_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram989_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696a59873956296719571a621862192a0a9409740914061a5))).map Grid.toRows)
private def box27686_16_gram989_run32 : Option (Grid 12) := box27686_16_gram989_run32Rows.map Grid.ofRows
private theorem box27686_16_gram989_run32_eq : (box27686_16_gram989_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696a59873956296719571a621862192a0a9409740914061a5)) = box27686_16_gram989_run32 := by decide +kernel

private theorem box27686_16_gram989_run : box27686_16_gram988_left.bind (run row27686Orientation.signs 47 0x86b996b898b696a59873956296719571a621862192a0a9409740914061a587a392a390a3a983a2738273527381732173a073a65376926352a34140313270a94097a387a392a390a38793a983a2735273a0739143a3715371437170313270) = box27686_16_gram989_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b696a59873956296719571a621862192a0a9409740914061a587a392a390a3a983a2738273527381732173a073a65376926352a34140313270a94097a387a392a390a38793a983a2735273a0739143a3715371437170313270 box27686_16_gram989_run0_eq (box27686_16_gram989_run32_eq)

def box27686_16_gram989 : Tree 12 := .close 47 0x86b996b898b696a59873956296719571a621862192a0a9409740914061a587a392a390a3a983a2738273527381732173a073a65376926352a34140313270a94097a387a392a390a38793a983a2735273a0739143a3715371437170313270
private theorem box27686_16_gram989_checked : box27686_16_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram988_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram989_run (by decide +kernel)

private def box27686_16_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram988_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a59873956296719571a6218621a9409740914061a592a3a273827381732173a653769263528741403192a03270a94087a392a390a38493a983a2735273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram990_run0 : Option (Grid 12) := box27686_16_gram990_run0Rows.map Grid.ofRows
private theorem box27686_16_gram990_run0_eq : (box27686_16_gram988_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a59873956296719571a6218621a9409740914061a592a3a273827381732173a653769263528741403192a03270a94087a392a390a38493a983a2735273a0739143a3715371437170313270)) = box27686_16_gram990_run0 := by decide +kernel

private def box27686_16_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram990_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b696a59873956296719571a621))).map Grid.toRows)
private def box27686_16_gram990_run32 : Option (Grid 12) := box27686_16_gram990_run32Rows.map Grid.ofRows
private theorem box27686_16_gram990_run32_eq : (box27686_16_gram990_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b696a59873956296719571a621)) = box27686_16_gram990_run32 := by decide +kernel

private theorem box27686_16_gram990_run : box27686_16_gram988_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b696a59873956296719571a6218621a9409740914061a592a3a273827381732173a653769263528741403192a03270a94087a392a390a38493a983a2735273a0739143a3715371437170313270) = box27686_16_gram990_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b696a59873956296719571a6218621a9409740914061a592a3a273827381732173a653769263528741403192a03270a94087a392a390a38493a983a2735273a0739143a3715371437170313270 box27686_16_gram990_run0_eq (box27686_16_gram990_run32_eq)

def box27686_16_gram990 : Tree 12 := .close 42 0x63b996b8b39898b696a59873956296719571a6218621a9409740914061a592a3a273827381732173a653769263528741403192a03270a94087a392a390a38493a983a2735273a0739143a3715371437170313270
private theorem box27686_16_gram990_checked : box27686_16_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram988_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram990_run (by decide +kernel)

def box27686_16_gram988 : Tree 12 := .split 11 0x984097408471a341a94084a7a073807375a1a471a051 3 7 (21897409496918) box27686_16_gram989 box27686_16_gram990
private theorem box27686_16_gram988_checked : box27686_16_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram987_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram988_run box27686_16_gram988_left_eq box27686_16_gram988_right_eq box27686_16_gram989_checked box27686_16_gram990_checked

private def box27686_16_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram987_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5987382739671a651a6218621762132a0974086b961a590a382a19671a651a621a9409740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a6536352a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3807387a175a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram991_run0 : Option (Grid 12) := box27686_16_gram991_run0Rows.map Grid.ofRows
private theorem box27686_16_gram991_run0_eq : (box27686_16_gram987_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5987382739671a651a6218621762132a0974086b961a590a382a19671a651a621a9409740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a6536352a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3807387a175a1a471a051a341)) = box27686_16_gram991_run0 := by decide +kernel

private def box27686_16_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram991_run0.bind (run row27686Orientation.signs 31 0x826186b996b898b661a5987382739671a651a6218621762132a0974086b961a590a382a19671a651a621a9409740914061a590a39873a2738273217376a2))).map Grid.toRows)
private def box27686_16_gram991_run32 : Option (Grid 12) := box27686_16_gram991_run32Rows.map Grid.ofRows
private theorem box27686_16_gram991_run32_eq : (box27686_16_gram991_run0.bind (run row27686Orientation.signs 31 0x826186b996b898b661a5987382739671a651a6218621762132a0974086b961a590a382a19671a651a621a9409740914061a590a39873a2738273217376a2)) = box27686_16_gram991_run32 := by decide +kernel

private theorem box27686_16_gram991_run : box27686_16_gram987_right.bind (run row27686Orientation.signs 63 0x826186b996b898b661a5987382739671a651a6218621762132a0974086b961a590a382a19671a651a621a9409740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a6536352a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3807387a175a1a471a051a341) = box27686_16_gram991_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x826186b996b898b661a5987382739671a651a6218621762132a0974086b961a590a382a19671a651a621a9409740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a6536352a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3807387a175a1a471a051a341 box27686_16_gram991_run0_eq (box27686_16_gram991_run32_eq)

def box27686_16_gram991 : Tree 12 := .close 63 0x826186b996b898b661a5987382739671a651a6218621762132a0974086b961a590a382a19671a651a621a9409740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a6536352a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3807387a175a1a471a051a341
private theorem box27686_16_gram991_checked : box27686_16_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram987_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram991_run (by decide +kernel)

def box27686_16_gram987 : Tree 12 := .split 19 0x84939840849384a787a350736372a3419731503140313270981080739143a471537143717031 1 10 (149210258988269) box27686_16_gram988 box27686_16_gram991
private theorem box27686_16_gram987_checked : box27686_16_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram986_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram987_run box27686_16_gram987_left_eq box27686_16_gram987_right_eq box27686_16_gram988_checked box27686_16_gram991_checked

private def box27686_16_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram986_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a58493a621984061a5a62161a5a62161a55041a62161a5a6536352547153715273807384a787a375a3a27321736372a3415031403132709143a471537143717031))).map Grid.toRows)
private def box27686_16_gram992_run0 : Option (Grid 12) := box27686_16_gram992_run0Rows.map Grid.ofRows
private theorem box27686_16_gram992_run0_eq : (box27686_16_gram986_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a58493a621984061a5a62161a5a62161a55041a62161a5a6536352547153715273807384a787a375a3a27321736372a3415031403132709143a471537143717031)) = box27686_16_gram992_run0 := by decide +kernel

private def box27686_16_gram992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram992_run0.bind (run row27686Orientation.signs 5 0x61a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_16_gram992_run32 : Option (Grid 12) := box27686_16_gram992_run32Rows.map Grid.ofRows
private theorem box27686_16_gram992_run32_eq : (box27686_16_gram992_run0.bind (run row27686Orientation.signs 5 0x61a5a62161a5a62161a5)) = box27686_16_gram992_run32 := by decide +kernel

private theorem box27686_16_gram992_run : box27686_16_gram986_right.bind (run row27686Orientation.signs 37 0x61a5a62161a5a62161a58493a621984061a5a62161a5a62161a55041a62161a5a6536352547153715273807384a787a375a3a27321736372a3415031403132709143a471537143717031) = box27686_16_gram992_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a62161a5a62161a58493a621984061a5a62161a5a62161a55041a62161a5a6536352547153715273807384a787a375a3a27321736372a3415031403132709143a471537143717031 box27686_16_gram992_run0_eq (box27686_16_gram992_run32_eq)

private def box27686_16_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram992_run32 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram992_left : Option (Grid 12) := box27686_16_gram992_leftRows.map Grid.ofRows
private theorem box27686_16_gram992_left_eq : splitChild? row27686Orientation.signs box27686_16_gram992_run32 0 0 1 10 (149210258988269) false = box27686_16_gram992_left := by decide +kernel

private def box27686_16_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram992_run32 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram992_right : Option (Grid 12) := box27686_16_gram992_rightRows.map Grid.ofRows
private theorem box27686_16_gram992_right_eq : splitChild? row27686Orientation.signs box27686_16_gram992_run32 0 0 1 10 (149210258988269) true = box27686_16_gram992_right := by decide +kernel

private def box27686_16_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram992_left.bind (run row27686Orientation.signs 32 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a273827352732173967182619741a6218621762132a0a940984097409540914086b961a590a38493a27382732173807382a196718471a05197415031a621762132a0a94098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a3a273a0738073507387a175a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_16_gram993_run0 : Option (Grid 12) := box27686_16_gram993_run0Rows.map Grid.ofRows
private theorem box27686_16_gram993_run0_eq : (box27686_16_gram992_left.bind (run row27686Orientation.signs 32 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a273827352732173967182619741a6218621762132a0a940984097409540914086b961a590a38493a27382732173807382a196718471a05197415031a621762132a0a94098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a3a273a0738073507387a175a1a471a371a051a341a621)) = box27686_16_gram993_run0 := by decide +kernel

private def box27686_16_gram993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram993_run0.bind (run row27686Orientation.signs 32 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a273827352732173967182619741a6218621762132a0a940984097409540914086b961a590a38493a27382732173807382a196718471a05197415031a621762132a0a9409840))).map Grid.toRows)
private def box27686_16_gram993_run32 : Option (Grid 12) := box27686_16_gram993_run32Rows.map Grid.ofRows
private theorem box27686_16_gram993_run32_eq : (box27686_16_gram993_run0.bind (run row27686Orientation.signs 32 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a273827352732173967182619741a6218621762132a0a940984097409540914086b961a590a38493a27382732173807382a196718471a05197415031a621762132a0a9409840)) = box27686_16_gram993_run32 := by decide +kernel

private def box27686_16_gram993_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram993_run32.bind (run row27686Orientation.signs 32 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a27382735273))).map Grid.toRows)
private def box27686_16_gram993_run64 : Option (Grid 12) := box27686_16_gram993_run64Rows.map Grid.ofRows
private theorem box27686_16_gram993_run64_eq : (box27686_16_gram993_run32.bind (run row27686Orientation.signs 32 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a27382735273)) = box27686_16_gram993_run64 := by decide +kernel

private def box27686_16_gram993_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram993_run64.bind (run row27686Orientation.signs 1 0x86a5))).map Grid.toRows)
private def box27686_16_gram993_run96 : Option (Grid 12) := box27686_16_gram993_run96Rows.map Grid.ofRows
private theorem box27686_16_gram993_run96_eq : (box27686_16_gram993_run64.bind (run row27686Orientation.signs 1 0x86a5)) = box27686_16_gram993_run96 := by decide +kernel

private theorem box27686_16_gram993_run : box27686_16_gram992_left.bind (run row27686Orientation.signs 97 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a273827352732173967182619741a6218621762132a0a940984097409540914086b961a590a38493a27382732173807382a196718471a05197415031a621762132a0a94098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a3a273a0738073507387a175a1a471a371a051a341a621) = box27686_16_gram993_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a273827352732173967182619741a6218621762132a0a940984097409540914086b961a590a38493a27382732173807382a196718471a05197415031a621762132a0a94098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a3a273a0738073507387a175a1a471a371a051a341a621 box27686_16_gram993_run0_eq (run_from_eq row27686Orientation.signs 32 33 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a273827352732173967182619741a6218621762132a0a940984097409540914086b961a590a38493a27382732173807382a196718471a05197415031a621762132a0a9409840 box27686_16_gram993_run32_eq (run_from_eq row27686Orientation.signs 32 1 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a27382735273 box27686_16_gram993_run64_eq (box27686_16_gram993_run96_eq)))

def box27686_16_gram993 : Tree 12 := .close 97 0x86a5a695a96595a3a693a9838573a3829562967198618261a621632192a032a0a94086b996b898b661a59671a6218621762186b998b661a592a390a3a273827352732173967182619741a6218621762132a0a940984097409540914086b961a590a38493a27382732173807382a196718471a05197415031a621762132a0a94098409740914061a587a390a38493a2732173807376a284715371a051a341a62132a0a940984084a761a587a3a273a0738073507387a175a1a471a371a051a341a621
private theorem box27686_16_gram993_checked : box27686_16_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram992_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram993_run (by decide +kernel)

private def box27686_16_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram992_right.bind (run row27686Orientation.signs 32 0x529696a595a3a693a953a382956296718261a6217621632192a032a0a940954086b996b898b661a592a390a39873a2738273527321739671a0515031a6218621762132a0a94098409740914061a597a387a390a38493a27382732173914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a3a273a073807387a175a154a182a1a471a051a341a621))).map Grid.toRows)
private def box27686_16_gram994_run0 : Option (Grid 12) := box27686_16_gram994_run0Rows.map Grid.ofRows
private theorem box27686_16_gram994_run0_eq : (box27686_16_gram992_right.bind (run row27686Orientation.signs 32 0x529696a595a3a693a953a382956296718261a6217621632192a032a0a940954086b996b898b661a592a390a39873a2738273527321739671a0515031a6218621762132a0a94098409740914061a597a387a390a38493a27382732173914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a3a273a073807387a175a154a182a1a471a051a341a621)) = box27686_16_gram994_run0 := by decide +kernel

private def box27686_16_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram994_run0.bind (run row27686Orientation.signs 32 0x529696a595a3a693a953a382956296718261a6217621632192a032a0a940954086b996b898b661a592a390a39873a2738273527321739671a0515031a6218621762132a0a94098409740914061a597a387a390a3))).map Grid.toRows)
private def box27686_16_gram994_run32 : Option (Grid 12) := box27686_16_gram994_run32Rows.map Grid.ofRows
private theorem box27686_16_gram994_run32_eq : (box27686_16_gram994_run0.bind (run row27686Orientation.signs 32 0x529696a595a3a693a953a382956296718261a6217621632192a032a0a940954086b996b898b661a592a390a39873a2738273527321739671a0515031a6218621762132a0a94098409740914061a597a387a390a3)) = box27686_16_gram994_run32 := by decide +kernel

private def box27686_16_gram994_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram994_run32.bind (run row27686Orientation.signs 10 0x529696a595a3a693a953a382956296718261a621))).map Grid.toRows)
private def box27686_16_gram994_run64 : Option (Grid 12) := box27686_16_gram994_run64Rows.map Grid.ofRows
private theorem box27686_16_gram994_run64_eq : (box27686_16_gram994_run32.bind (run row27686Orientation.signs 10 0x529696a595a3a693a953a382956296718261a621)) = box27686_16_gram994_run64 := by decide +kernel

private theorem box27686_16_gram994_run : box27686_16_gram992_right.bind (run row27686Orientation.signs 74 0x529696a595a3a693a953a382956296718261a6217621632192a032a0a940954086b996b898b661a592a390a39873a2738273527321739671a0515031a6218621762132a0a94098409740914061a597a387a390a38493a27382732173914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a3a273a073807387a175a154a182a1a471a051a341a621) = box27686_16_gram994_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x529696a595a3a693a953a382956296718261a6217621632192a032a0a940954086b996b898b661a592a390a39873a2738273527321739671a0515031a6218621762132a0a94098409740914061a597a387a390a38493a27382732173914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a3a273a073807387a175a154a182a1a471a051a341a621 box27686_16_gram994_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x529696a595a3a693a953a382956296718261a6217621632192a032a0a940954086b996b898b661a592a390a39873a2738273527321739671a0515031a6218621762132a0a94098409740914061a597a387a390a3 box27686_16_gram994_run32_eq (box27686_16_gram994_run64_eq))

def box27686_16_gram994 : Tree 12 := .close 74 0x529696a595a3a693a953a382956296718261a6217621632192a032a0a940954086b996b898b661a592a390a39873a2738273527321739671a0515031a6218621762132a0a94098409740914061a597a387a390a38493a27382732173914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a3a273a073807387a175a154a182a1a471a051a341a621
private theorem box27686_16_gram994_checked : box27686_16_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram992_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram994_run (by decide +kernel)

def box27686_16_gram992 : Tree 12 := .split 37 0x61a5a62161a5a62161a58493a621984061a5a62161a5a62161a55041a62161a5a6536352547153715273807384a787a375a3a27321736372a3415031403132709143a471537143717031 1 10 (149210258988269) box27686_16_gram993 box27686_16_gram994
private theorem box27686_16_gram992_checked : box27686_16_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram986_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram992_run box27686_16_gram992_left_eq box27686_16_gram992_right_eq box27686_16_gram993_checked box27686_16_gram994_checked

def box27686_16_gram986 : Tree 12 := .split 1 0x87a3 1 7 (-79948863757265) box27686_16_gram987 box27686_16_gram992
private theorem box27686_16_gram986_checked : box27686_16_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram985_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram986_run box27686_16_gram986_left_eq box27686_16_gram986_right_eq box27686_16_gram987_checked box27686_16_gram992_checked

private def box27686_16_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram985_right.bind (run row27686Orientation.signs 3 0x87a391434371))).map Grid.toRows)
private def box27686_16_gram995_run0 : Option (Grid 12) := box27686_16_gram995_run0Rows.map Grid.ofRows
private theorem box27686_16_gram995_run0_eq : (box27686_16_gram985_right.bind (run row27686Orientation.signs 3 0x87a391434371)) = box27686_16_gram995_run0 := by decide +kernel

private theorem box27686_16_gram995_run : box27686_16_gram985_right.bind (run row27686Orientation.signs 3 0x87a391434371) = box27686_16_gram995_run0 :=
  box27686_16_gram995_run0_eq

private def box27686_16_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram995_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram995_left : Option (Grid 12) := box27686_16_gram995_leftRows.map Grid.ofRows
private theorem box27686_16_gram995_left_eq : splitChild? row27686Orientation.signs box27686_16_gram995_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram995_left := by decide +kernel

private def box27686_16_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram995_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram995_right : Option (Grid 12) := box27686_16_gram995_rightRows.map Grid.ofRows
private theorem box27686_16_gram995_right_eq : splitChild? row27686Orientation.signs box27686_16_gram995_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram995_right := by decide +kernel

private def box27686_16_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram995_left.bind (run row27686Orientation.signs 22 0x84939840847184a7879384939840974084a787a38493a341403132709810807350739143a471437197317031))).map Grid.toRows)
private def box27686_16_gram996_run0 : Option (Grid 12) := box27686_16_gram996_run0Rows.map Grid.ofRows
private theorem box27686_16_gram996_run0_eq : (box27686_16_gram995_left.bind (run row27686Orientation.signs 22 0x84939840847184a7879384939840974084a787a38493a341403132709810807350739143a471437197317031)) = box27686_16_gram996_run0 := by decide +kernel

private theorem box27686_16_gram996_run : box27686_16_gram995_left.bind (run row27686Orientation.signs 22 0x84939840847184a7879384939840974084a787a38493a341403132709810807350739143a471437197317031) = box27686_16_gram996_run0 :=
  box27686_16_gram996_run0_eq

private def box27686_16_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram996_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram996_left : Option (Grid 12) := box27686_16_gram996_leftRows.map Grid.ofRows
private theorem box27686_16_gram996_left_eq : splitChild? row27686Orientation.signs box27686_16_gram996_run0 0 0 1 10 (149210258988269) false = box27686_16_gram996_left := by decide +kernel

private def box27686_16_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram996_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram996_right : Option (Grid 12) := box27686_16_gram996_rightRows.map Grid.ofRows
private theorem box27686_16_gram996_right_eq : splitChild? row27686Orientation.signs box27686_16_gram996_run0 0 0 1 10 (149210258988269) true = box27686_16_gram996_right := by decide +kernel

private def box27686_16_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram996_left.bind (run row27686Orientation.signs 24 0xb398b783987387419740b39890a3819398738471a94097409140b79497a387a390a3a983a341a940a07375a1a471a051))).map Grid.toRows)
private def box27686_16_gram997_run0 : Option (Grid 12) := box27686_16_gram997_run0Rows.map Grid.ofRows
private theorem box27686_16_gram997_run0_eq : (box27686_16_gram996_left.bind (run row27686Orientation.signs 24 0xb398b783987387419740b39890a3819398738471a94097409140b79497a387a390a3a983a341a940a07375a1a471a051)) = box27686_16_gram997_run0 := by decide +kernel

private theorem box27686_16_gram997_run : box27686_16_gram996_left.bind (run row27686Orientation.signs 24 0xb398b783987387419740b39890a3819398738471a94097409140b79497a387a390a3a983a341a940a07375a1a471a051) = box27686_16_gram997_run0 :=
  box27686_16_gram997_run0_eq

private def box27686_16_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram997_run0 0 0 3 7 (33834872648564) false).map Grid.toRows)
private def box27686_16_gram997_left : Option (Grid 12) := box27686_16_gram997_leftRows.map Grid.ofRows
private theorem box27686_16_gram997_left_eq : splitChild? row27686Orientation.signs box27686_16_gram997_run0 0 0 3 7 (33834872648564) false = box27686_16_gram997_left := by decide +kernel

private def box27686_16_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram997_run0 0 0 3 7 (33834872648564) true).map Grid.toRows)
private def box27686_16_gram997_right : Option (Grid 12) := box27686_16_gram997_rightRows.map Grid.ofRows
private theorem box27686_16_gram997_right_eq : splitChild? row27686Orientation.signs box27686_16_gram997_run0 0 0 3 7 (33834872648564) true = box27686_16_gram997_right := by decide +kernel

private def box27686_16_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram997_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b2a3b573ba32b732b781b261a621b398b19861a5b265b794b184b2a3b1939873b573a273527381732173a653b7926352874192a03270a9409740b39884a7b26597a387a392a384938193a9839873b573a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram998_run0 : Option (Grid 12) := box27686_16_gram998_run0Rows.map Grid.ofRows
private theorem box27686_16_gram998_run0_eq : (box27686_16_gram997_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b2a3b573ba32b732b781b261a621b398b19861a5b265b794b184b2a3b1939873b573a273527381732173a653b7926352874192a03270a9409740b39884a7b26597a387a392a384938193a9839873b573a2735273a07391436372a3715371437170313270)) = box27686_16_gram998_run0 := by decide +kernel

private def box27686_16_gram998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram998_run0.bind (run row27686Orientation.signs 21 0x21b661a5b175b2a3b573ba32b732b781b261a621b398b19861a5b265b794b184b2a3b1939873b573a273))).map Grid.toRows)
private def box27686_16_gram998_run32 : Option (Grid 12) := box27686_16_gram998_run32Rows.map Grid.ofRows
private theorem box27686_16_gram998_run32_eq : (box27686_16_gram998_run0.bind (run row27686Orientation.signs 21 0x21b661a5b175b2a3b573ba32b732b781b261a621b398b19861a5b265b794b184b2a3b1939873b573a273)) = box27686_16_gram998_run32 := by decide +kernel

private theorem box27686_16_gram998_run : box27686_16_gram997_left.bind (run row27686Orientation.signs 53 0x21b661a5b175b2a3b573ba32b732b781b261a621b398b19861a5b265b794b184b2a3b1939873b573a273527381732173a653b7926352874192a03270a9409740b39884a7b26597a387a392a384938193a9839873b573a2735273a07391436372a3715371437170313270) = box27686_16_gram998_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x21b661a5b175b2a3b573ba32b732b781b261a621b398b19861a5b265b794b184b2a3b1939873b573a273527381732173a653b7926352874192a03270a9409740b39884a7b26597a387a392a384938193a9839873b573a2735273a07391436372a3715371437170313270 box27686_16_gram998_run0_eq (box27686_16_gram998_run32_eq)

def box27686_16_gram998 : Tree 12 := .close 53 0x21b661a5b175b2a3b573ba32b732b781b261a621b398b19861a5b265b794b184b2a3b1939873b573a273527381732173a653b7926352874192a03270a9409740b39884a7b26597a387a392a384938193a9839873b573a2735273a07391436372a3715371437170313270
private theorem box27686_16_gram998_checked : box27686_16_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram997_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram998_run (by decide +kernel)

private def box27686_16_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram997_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573b792ba81a62192a0b740b398b198b09861a5b265917498a392a3b193a9839783b0839873b573a2735273817321738073a65363523270a9409740b39887a398735273a07391436372a371537143717031))).map Grid.toRows)
private def box27686_16_gram999_run0 : Option (Grid 12) := box27686_16_gram999_run0Rows.map Grid.ofRows
private theorem box27686_16_gram999_run0_eq : (box27686_16_gram997_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573b792ba81a62192a0b740b398b198b09861a5b265917498a392a3b193a9839783b0839873b573a2735273817321738073a65363523270a9409740b39887a398735273a07391436372a371537143717031)) = box27686_16_gram999_run0 := by decide +kernel

private def box27686_16_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram999_run0.bind (run row27686Orientation.signs 13 0x21b6b1a561a5b2a3b573b792ba81a62192a0b740b398b198b098))).map Grid.toRows)
private def box27686_16_gram999_run32 : Option (Grid 12) := box27686_16_gram999_run32Rows.map Grid.ofRows
private theorem box27686_16_gram999_run32_eq : (box27686_16_gram999_run0.bind (run row27686Orientation.signs 13 0x21b6b1a561a5b2a3b573b792ba81a62192a0b740b398b198b098)) = box27686_16_gram999_run32 := by decide +kernel

private theorem box27686_16_gram999_run : box27686_16_gram997_right.bind (run row27686Orientation.signs 45 0x21b6b1a561a5b2a3b573b792ba81a62192a0b740b398b198b09861a5b265917498a392a3b193a9839783b0839873b573a2735273817321738073a65363523270a9409740b39887a398735273a07391436372a371537143717031) = box27686_16_gram999_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x21b6b1a561a5b2a3b573b792ba81a62192a0b740b398b198b09861a5b265917498a392a3b193a9839783b0839873b573a2735273817321738073a65363523270a9409740b39887a398735273a07391436372a371537143717031 box27686_16_gram999_run0_eq (box27686_16_gram999_run32_eq)

def box27686_16_gram999 : Tree 12 := .close 45 0x21b6b1a561a5b2a3b573b792ba81a62192a0b740b398b198b09861a5b265917498a392a3b193a9839783b0839873b573a2735273817321738073a65363523270a9409740b39887a398735273a07391436372a371537143717031
private theorem box27686_16_gram999_checked : box27686_16_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram997_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram999_run (by decide +kernel)

def box27686_16_gram997 : Tree 12 := .split 24 0xb398b783987387419740b39890a3819398738471a94097409140b79497a387a390a3a983a341a940a07375a1a471a051 3 7 (33834872648564) box27686_16_gram998 box27686_16_gram999
private theorem box27686_16_gram997_checked : box27686_16_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram996_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram997_run box27686_16_gram997_left_eq box27686_16_gram997_right_eq box27686_16_gram998_checked box27686_16_gram999_checked

private def box27686_16_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram996_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a651a6218621762186b961a582a39671a6219740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a65391436352403132a0a94043a787a3a273527363725371a34132a0a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1000_run0 : Option (Grid 12) := box27686_16_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1000_run0_eq : (box27686_16_gram996_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a651a6218621762186b961a582a39671a6219740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a65391436352403132a0a94043a787a3a273527363725371a34132a0a273a07375a1a471a051a341)) = box27686_16_gram1000_run0 := by decide +kernel

private def box27686_16_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1000_run0.bind (run row27686Orientation.signs 20 0x869186b996b898b661a59671a651a6218621762186b961a582a39671a6219740914061a590a39873))).map Grid.toRows)
private def box27686_16_gram1000_run32 : Option (Grid 12) := box27686_16_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1000_run32_eq : (box27686_16_gram1000_run0.bind (run row27686Orientation.signs 20 0x869186b996b898b661a59671a651a6218621762186b961a582a39671a6219740914061a590a39873)) = box27686_16_gram1000_run32 := by decide +kernel

private theorem box27686_16_gram1000_run : box27686_16_gram996_right.bind (run row27686Orientation.signs 52 0x869186b996b898b661a59671a651a6218621762186b961a582a39671a6219740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a65391436352403132a0a94043a787a3a273527363725371a34132a0a273a07375a1a471a051a341) = box27686_16_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x869186b996b898b661a59671a651a6218621762186b961a582a39671a6219740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a65391436352403132a0a94043a787a3a273527363725371a34132a0a273a07375a1a471a051a341 box27686_16_gram1000_run0_eq (box27686_16_gram1000_run32_eq)

def box27686_16_gram1000 : Tree 12 := .close 52 0x869186b996b898b661a59671a651a6218621762186b961a582a39671a6219740914061a590a39873a2738273217376a2a62132a0a940974061a590a3a2732173a65391436352403132a0a94043a787a3a273527363725371a34132a0a273a07375a1a471a051a341
private theorem box27686_16_gram1000_checked : box27686_16_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram996_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1000_run (by decide +kernel)

def box27686_16_gram996 : Tree 12 := .split 22 0x84939840847184a7879384939840974084a787a38493a341403132709810807350739143a471437197317031 1 10 (149210258988269) box27686_16_gram997 box27686_16_gram1000
private theorem box27686_16_gram996_checked : box27686_16_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram995_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram996_run box27686_16_gram996_left_eq box27686_16_gram996_right_eq box27686_16_gram997_checked box27686_16_gram1000_checked

private def box27686_16_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram995_right.bind (run row27686Orientation.signs 15 0x21735073637253719731503140313270914375a1a4716371537143717031))).map Grid.toRows)
private def box27686_16_gram1001_run0 : Option (Grid 12) := box27686_16_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1001_run0_eq : (box27686_16_gram995_right.bind (run row27686Orientation.signs 15 0x21735073637253719731503140313270914375a1a4716371537143717031)) = box27686_16_gram1001_run0 := by decide +kernel

private theorem box27686_16_gram1001_run : box27686_16_gram995_right.bind (run row27686Orientation.signs 15 0x21735073637253719731503140313270914375a1a4716371537143717031) = box27686_16_gram1001_run0 :=
  box27686_16_gram1001_run0_eq

private def box27686_16_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1001_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1001_left : Option (Grid 12) := box27686_16_gram1001_leftRows.map Grid.ofRows
private theorem box27686_16_gram1001_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1001_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1001_left := by decide +kernel

private def box27686_16_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1001_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1001_right : Option (Grid 12) := box27686_16_gram1001_rightRows.map Grid.ofRows
private theorem box27686_16_gram1001_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1001_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1001_right := by decide +kernel

private def box27686_16_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1001_left.bind (run row27686Orientation.signs 32 0x9761763163a996b898b697a3a9838621984086b996b898b6807387329671826186219840974086b961a590a382a19671a6217621a94098409740914061a590a3a273827376a2a62161a58493a621a940984061a587a390a3a0738073a653635284715371a341a94084a7a67587a3a273527387a175a1a471a371a051a341))).map Grid.toRows)
private def box27686_16_gram1002_run0 : Option (Grid 12) := box27686_16_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1002_run0_eq : (box27686_16_gram1001_left.bind (run row27686Orientation.signs 32 0x9761763163a996b898b697a3a9838621984086b996b898b6807387329671826186219840974086b961a590a382a19671a6217621a94098409740914061a590a3a273827376a2a62161a58493a621a940984061a587a390a3a0738073a653635284715371a341a94084a7a67587a3a273527387a175a1a471a371a051a341)) = box27686_16_gram1002_run0 := by decide +kernel

private def box27686_16_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1002_run0.bind (run row27686Orientation.signs 31 0x9761763163a996b898b697a3a9838621984086b996b898b6807387329671826186219840974086b961a590a382a19671a6217621a94098409740914061a5))).map Grid.toRows)
private def box27686_16_gram1002_run32 : Option (Grid 12) := box27686_16_gram1002_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1002_run32_eq : (box27686_16_gram1002_run0.bind (run row27686Orientation.signs 31 0x9761763163a996b898b697a3a9838621984086b996b898b6807387329671826186219840974086b961a590a382a19671a6217621a94098409740914061a5)) = box27686_16_gram1002_run32 := by decide +kernel

private theorem box27686_16_gram1002_run : box27686_16_gram1001_left.bind (run row27686Orientation.signs 63 0x9761763163a996b898b697a3a9838621984086b996b898b6807387329671826186219840974086b961a590a382a19671a6217621a94098409740914061a590a3a273827376a2a62161a58493a621a940984061a587a390a3a0738073a653635284715371a341a94084a7a67587a3a273527387a175a1a471a371a051a341) = box27686_16_gram1002_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x9761763163a996b898b697a3a9838621984086b996b898b6807387329671826186219840974086b961a590a382a19671a6217621a94098409740914061a590a3a273827376a2a62161a58493a621a940984061a587a390a3a0738073a653635284715371a341a94084a7a67587a3a273527387a175a1a471a371a051a341 box27686_16_gram1002_run0_eq (box27686_16_gram1002_run32_eq)

def box27686_16_gram1002 : Tree 12 := .close 63 0x9761763163a996b898b697a3a9838621984086b996b898b6807387329671826186219840974086b961a590a382a19671a6217621a94098409740914061a590a3a273827376a2a62161a58493a621a940984061a587a390a3a0738073a653635284715371a341a94084a7a67587a3a273527387a175a1a471a371a051a341
private theorem box27686_16_gram1002_checked : box27686_16_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1001_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1002_run (by decide +kernel)

private def box27686_16_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1001_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598738273217382a19671a651a6218621762132a09740914086b961a587a396a390a39873a273827321739143635282a19671a051a341973150314031a62132a0a94098409740914043a761a590a38493a27352732173a0738073a6537653914363525371a341403132a0a940984084a743a7a67587a380a3a2735273a07387a175a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1003_run0 : Option (Grid 12) := box27686_16_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1003_run0_eq : (box27686_16_gram1001_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598738273217382a19671a651a6218621762132a09740914086b961a587a396a390a39873a273827321739143635282a19671a051a341973150314031a62132a0a94098409740914043a761a590a38493a27352732173a0738073a6537653914363525371a341403132a0a940984084a743a7a67587a380a3a2735273a07387a175a1a471a051a341)) = box27686_16_gram1003_run0 := by decide +kernel

private def box27686_16_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1003_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598738273217382a19671a651a6218621762132a09740914086b961a587a396a390a39873a273827321739143635282a19671a051a341973150314031a62132a0a940984097409140))).map Grid.toRows)
private def box27686_16_gram1003_run32 : Option (Grid 12) := box27686_16_gram1003_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1003_run32_eq : (box27686_16_gram1003_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598738273217382a19671a651a6218621762132a09740914086b961a587a396a390a39873a273827321739143635282a19671a051a341973150314031a62132a0a940984097409140)) = box27686_16_gram1003_run32 := by decide +kernel

private def box27686_16_gram1003_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1003_run32.bind (run row27686Orientation.signs 9 0x862186b996b898b661a598738273217382a1))).map Grid.toRows)
private def box27686_16_gram1003_run64 : Option (Grid 12) := box27686_16_gram1003_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1003_run64_eq : (box27686_16_gram1003_run32.bind (run row27686Orientation.signs 9 0x862186b996b898b661a598738273217382a1)) = box27686_16_gram1003_run64 := by decide +kernel

private theorem box27686_16_gram1003_run : box27686_16_gram1001_right.bind (run row27686Orientation.signs 73 0x862186b996b898b661a598738273217382a19671a651a6218621762132a09740914086b961a587a396a390a39873a273827321739143635282a19671a051a341973150314031a62132a0a94098409740914043a761a590a38493a27352732173a0738073a6537653914363525371a341403132a0a940984084a743a7a67587a380a3a2735273a07387a175a1a471a051a341) = box27686_16_gram1003_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x862186b996b898b661a598738273217382a19671a651a6218621762132a09740914086b961a587a396a390a39873a273827321739143635282a19671a051a341973150314031a62132a0a94098409740914043a761a590a38493a27352732173a0738073a6537653914363525371a341403132a0a940984084a743a7a67587a380a3a2735273a07387a175a1a471a051a341 box27686_16_gram1003_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x862186b996b898b661a598738273217382a19671a651a6218621762132a09740914086b961a587a396a390a39873a273827321739143635282a19671a051a341973150314031a62132a0a940984097409140 box27686_16_gram1003_run32_eq (box27686_16_gram1003_run64_eq))

def box27686_16_gram1003 : Tree 12 := .close 73 0x862186b996b898b661a598738273217382a19671a651a6218621762132a09740914086b961a587a396a390a39873a273827321739143635282a19671a051a341973150314031a62132a0a94098409740914043a761a590a38493a27352732173a0738073a6537653914363525371a341403132a0a940984084a743a7a67587a380a3a2735273a07387a175a1a471a051a341
private theorem box27686_16_gram1003_checked : box27686_16_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1001_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1003_run (by decide +kernel)

def box27686_16_gram1001 : Tree 12 := .split 15 0x21735073637253719731503140313270914375a1a4716371537143717031 1 10 (149210258988269) box27686_16_gram1002 box27686_16_gram1003
private theorem box27686_16_gram1001_checked : box27686_16_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram995_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1001_run box27686_16_gram1001_left_eq box27686_16_gram1001_right_eq box27686_16_gram1002_checked box27686_16_gram1003_checked

def box27686_16_gram995 : Tree 12 := .split 3 0x87a391434371 1 7 (-79948863757265) box27686_16_gram996 box27686_16_gram1001
private theorem box27686_16_gram995_checked : box27686_16_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram985_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram995_run box27686_16_gram995_left_eq box27686_16_gram995_right_eq box27686_16_gram996_checked box27686_16_gram1001_checked

def box27686_16_gram985 : Tree 12 := .split 2 0xa34175a1 3 7 (27866141072741) box27686_16_gram986 box27686_16_gram995
theorem box27686_16_gram985_checked : box27686_16_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram969_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram985_run box27686_16_gram985_left_eq box27686_16_gram985_right_eq box27686_16_gram986_checked box27686_16_gram995_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
