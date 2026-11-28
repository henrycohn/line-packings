module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram670_left.bind (run row27686Orientation.signs 11 0x843140313270a0739853954391435471537143717031))).map Grid.toRows)
private def box27686_27_gram671_run0 : Option (Grid 12) := box27686_27_gram671_run0Rows.map Grid.ofRows
private theorem box27686_27_gram671_run0_eq : (box27686_27_gram670_left.bind (run row27686Orientation.signs 11 0x843140313270a0739853954391435471537143717031)) = box27686_27_gram671_run0 := by decide +kernel

private theorem box27686_27_gram671_run : box27686_27_gram670_left.bind (run row27686Orientation.signs 11 0x843140313270a0739853954391435471537143717031) = box27686_27_gram671_run0 :=
  box27686_27_gram671_run0_eq

private def box27686_27_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram671_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram671_left : Option (Grid 12) := box27686_27_gram671_leftRows.map Grid.ofRows
private theorem box27686_27_gram671_left_eq : splitChild? row27686Orientation.signs box27686_27_gram671_run0 0 0 1 10 (129705310144092) false = box27686_27_gram671_left := by decide +kernel

private def box27686_27_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram671_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram671_right : Option (Grid 12) := box27686_27_gram671_rightRows.map Grid.ofRows
private theorem box27686_27_gram671_right_eq : splitChild? row27686Orientation.signs box27686_27_gram671_run0 0 0 1 10 (129705310144092) true = box27686_27_gram671_right := by decide +kernel

private def box27686_27_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram671_left.bind (run row27686Orientation.signs 19 0x90a38493a983a9409840632080a384936052809184715371a041504187a3527375a1a471a371))).map Grid.toRows)
private def box27686_27_gram672_run0 : Option (Grid 12) := box27686_27_gram672_run0Rows.map Grid.ofRows
private theorem box27686_27_gram672_run0_eq : (box27686_27_gram671_left.bind (run row27686Orientation.signs 19 0x90a38493a983a9409840632080a384936052809184715371a041504187a3527375a1a471a371)) = box27686_27_gram672_run0 := by decide +kernel

private theorem box27686_27_gram672_run : box27686_27_gram671_left.bind (run row27686Orientation.signs 19 0x90a38493a983a9409840632080a384936052809184715371a041504187a3527375a1a471a371) = box27686_27_gram672_run0 :=
  box27686_27_gram672_run0_eq

private def box27686_27_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram672_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram672_left : Option (Grid 12) := box27686_27_gram672_leftRows.map Grid.ofRows
private theorem box27686_27_gram672_left_eq : splitChild? row27686Orientation.signs box27686_27_gram672_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram672_left := by decide +kernel

private def box27686_27_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram672_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram672_right : Option (Grid 12) := box27686_27_gram672_rightRows.map Grid.ofRows
private theorem box27686_27_gram672_right_eq : splitChild? row27686Orientation.signs box27686_27_gram672_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram672_right := by decide +kernel

private def box27686_27_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram672_left.bind (run row27686Orientation.signs 27 0x96a1a675b7837632b39861a5b79487939873a6536352a9405273a041403132709840974097a387a375a390a39143a371537143717031))).map Grid.toRows)
private def box27686_27_gram673_run0 : Option (Grid 12) := box27686_27_gram673_run0Rows.map Grid.ofRows
private theorem box27686_27_gram673_run0_eq : (box27686_27_gram672_left.bind (run row27686Orientation.signs 27 0x96a1a675b7837632b39861a5b79487939873a6536352a9405273a041403132709840974097a387a375a390a39143a371537143717031)) = box27686_27_gram673_run0 := by decide +kernel

private theorem box27686_27_gram673_run : box27686_27_gram672_left.bind (run row27686Orientation.signs 27 0x96a1a675b7837632b39861a5b79487939873a6536352a9405273a041403132709840974097a387a375a390a39143a371537143717031) = box27686_27_gram673_run0 :=
  box27686_27_gram673_run0_eq

private def box27686_27_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram673_run0 0 0 1 7 (-90355988240426) false).map Grid.toRows)
private def box27686_27_gram673_left : Option (Grid 12) := box27686_27_gram673_leftRows.map Grid.ofRows
private theorem box27686_27_gram673_left_eq : splitChild? row27686Orientation.signs box27686_27_gram673_run0 0 0 1 7 (-90355988240426) false = box27686_27_gram673_left := by decide +kernel

private def box27686_27_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram673_run0 0 0 1 7 (-90355988240426) true).map Grid.toRows)
private def box27686_27_gram673_right : Option (Grid 12) := box27686_27_gram673_rightRows.map Grid.ofRows
private theorem box27686_27_gram673_right_eq : splitChild? row27686Orientation.signs box27686_27_gram673_run0 0 0 1 7 (-90355988240426) true = box27686_27_gram673_right := by decide +kernel

private def box27686_27_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram673_left.bind (run row27686Orientation.signs 32 0x926592a39573527395629652957153713270a940974095b6529696a5a675957497a396a395a392a3a983b573a273a6539143635275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram674_run0 : Option (Grid 12) := box27686_27_gram674_run0Rows.map Grid.ofRows
private theorem box27686_27_gram674_run0_eq : (box27686_27_gram673_left.bind (run row27686Orientation.signs 32 0x926592a39573527395629652957153713270a940974095b6529696a5a675957497a396a395a392a3a983b573a273a6539143635275a1a4715471a3716371537143717031)) = box27686_27_gram674_run0 := by decide +kernel

private def box27686_27_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram674_run0.bind (run row27686Orientation.signs 2 0x926592a3))).map Grid.toRows)
private def box27686_27_gram674_run32 : Option (Grid 12) := box27686_27_gram674_run32Rows.map Grid.ofRows
private theorem box27686_27_gram674_run32_eq : (box27686_27_gram674_run0.bind (run row27686Orientation.signs 2 0x926592a3)) = box27686_27_gram674_run32 := by decide +kernel

private theorem box27686_27_gram674_run : box27686_27_gram673_left.bind (run row27686Orientation.signs 34 0x926592a39573527395629652957153713270a940974095b6529696a5a675957497a396a395a392a3a983b573a273a6539143635275a1a4715471a3716371537143717031) = box27686_27_gram674_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x926592a39573527395629652957153713270a940974095b6529696a5a675957497a396a395a392a3a983b573a273a6539143635275a1a4715471a3716371537143717031 box27686_27_gram674_run0_eq (box27686_27_gram674_run32_eq)

def box27686_27_gram674 : Tree 12 := .close 34 0x926592a39573527395629652957153713270a940974095b6529696a5a675957497a396a395a392a3a983b573a273a6539143635275a1a4715471a3716371537143717031
private theorem box27686_27_gram674_checked : box27686_27_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram673_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram674_run (by decide +kernel)

private def box27686_27_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram673_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a5a6939873635295715371862182703270a940974086b961a597a387a396a395a375a380a3a9838273527381732173a0738073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram675_run0 : Option (Grid 12) := box27686_27_gram675_run0Rows.map Grid.ofRows
private theorem box27686_27_gram675_run0_eq : (box27686_27_gram673_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a5a6939873635295715371862182703270a940974086b961a597a387a396a395a375a380a3a9838273527381732173a0738073a6539143635275a1a471a3716371537143717031)) = box27686_27_gram675_run0 := by decide +kernel

private def box27686_27_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram675_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b696a5a69398736352))).map Grid.toRows)
private def box27686_27_gram675_run32 : Option (Grid 12) := box27686_27_gram675_run32Rows.map Grid.ofRows
private theorem box27686_27_gram675_run32_eq : (box27686_27_gram675_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b696a5a69398736352)) = box27686_27_gram675_run32 := by decide +kernel

private theorem box27686_27_gram675_run : box27686_27_gram673_right.bind (run row27686Orientation.signs 39 0x63b8b39898b696a5a6939873635295715371862182703270a940974086b961a597a387a396a395a375a380a3a9838273527381732173a0738073a6539143635275a1a471a3716371537143717031) = box27686_27_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b8b39898b696a5a6939873635295715371862182703270a940974086b961a597a387a396a395a375a380a3a9838273527381732173a0738073a6539143635275a1a471a3716371537143717031 box27686_27_gram675_run0_eq (box27686_27_gram675_run32_eq)

def box27686_27_gram675 : Tree 12 := .close 39 0x63b8b39898b696a5a6939873635295715371862182703270a940974086b961a597a387a396a395a375a380a3a9838273527381732173a0738073a6539143635275a1a471a3716371537143717031
private theorem box27686_27_gram675_checked : box27686_27_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram673_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram675_run (by decide +kernel)

def box27686_27_gram673 : Tree 12 := .split 27 0x96a1a675b7837632b39861a5b79487939873a6536352a9405273a041403132709840974097a387a375a390a39143a371537143717031 1 7 (-90355988240426) box27686_27_gram674 box27686_27_gram675
private theorem box27686_27_gram673_checked : box27686_27_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram673_run box27686_27_gram673_left_eq box27686_27_gram673_right_eq box27686_27_gram674_checked box27686_27_gram675_checked

private def box27686_27_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram672_right.bind (run row27686Orientation.signs 32 0x76939683975376929562635276919681862186b996b898b6529696a561a5a6939562862186b996b88273817396a163718741862186b996b8a67582738173763296a184718741862161a5a67582738173a653635276328471874192a38493a983978398739573a2735273817321736352847187413270a9409740914097a387a390a38493a9835273a073a371703132709840))).map Grid.toRows)
private def box27686_27_gram676_run0 : Option (Grid 12) := box27686_27_gram676_run0Rows.map Grid.ofRows
private theorem box27686_27_gram676_run0_eq : (box27686_27_gram672_right.bind (run row27686Orientation.signs 32 0x76939683975376929562635276919681862186b996b898b6529696a561a5a6939562862186b996b88273817396a163718741862186b996b8a67582738173763296a184718741862161a5a67582738173a653635276328471874192a38493a983978398739573a2735273817321736352847187413270a9409740914097a387a390a38493a9835273a073a371703132709840)) = box27686_27_gram676_run0 := by decide +kernel

private def box27686_27_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram676_run0.bind (run row27686Orientation.signs 32 0x76939683975376929562635276919681862186b996b898b6529696a561a5a6939562862186b996b88273817396a163718741862186b996b8a67582738173763296a184718741862161a5a67582738173a653))).map Grid.toRows)
private def box27686_27_gram676_run32 : Option (Grid 12) := box27686_27_gram676_run32Rows.map Grid.ofRows
private theorem box27686_27_gram676_run32_eq : (box27686_27_gram676_run0.bind (run row27686Orientation.signs 32 0x76939683975376929562635276919681862186b996b898b6529696a561a5a6939562862186b996b88273817396a163718741862186b996b8a67582738173763296a184718741862161a5a67582738173a653)) = box27686_27_gram676_run32 := by decide +kernel

private def box27686_27_gram676_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram676_run32.bind (run row27686Orientation.signs 9 0x769396839753769295626352769196818621))).map Grid.toRows)
private def box27686_27_gram676_run64 : Option (Grid 12) := box27686_27_gram676_run64Rows.map Grid.ofRows
private theorem box27686_27_gram676_run64_eq : (box27686_27_gram676_run32.bind (run row27686Orientation.signs 9 0x769396839753769295626352769196818621)) = box27686_27_gram676_run64 := by decide +kernel

private theorem box27686_27_gram676_run : box27686_27_gram672_right.bind (run row27686Orientation.signs 73 0x76939683975376929562635276919681862186b996b898b6529696a561a5a6939562862186b996b88273817396a163718741862186b996b8a67582738173763296a184718741862161a5a67582738173a653635276328471874192a38493a983978398739573a2735273817321736352847187413270a9409740914097a387a390a38493a9835273a073a371703132709840) = box27686_27_gram676_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x76939683975376929562635276919681862186b996b898b6529696a561a5a6939562862186b996b88273817396a163718741862186b996b8a67582738173763296a184718741862161a5a67582738173a653635276328471874192a38493a983978398739573a2735273817321736352847187413270a9409740914097a387a390a38493a9835273a073a371703132709840 box27686_27_gram676_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x76939683975376929562635276919681862186b996b898b6529696a561a5a6939562862186b996b88273817396a163718741862186b996b8a67582738173763296a184718741862161a5a67582738173a653 box27686_27_gram676_run32_eq (box27686_27_gram676_run64_eq))

def box27686_27_gram676 : Tree 12 := .close 73 0x76939683975376929562635276919681862186b996b898b6529696a561a5a6939562862186b996b88273817396a163718741862186b996b8a67582738173763296a184718741862161a5a67582738173a653635276328471874192a38493a983978398739573a2735273817321736352847187413270a9409740914097a387a390a38493a9835273a073a371703132709840
private theorem box27686_27_gram676_checked : box27686_27_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram672_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram676_run (by decide +kernel)

def box27686_27_gram672 : Tree 12 := .split 19 0x90a38493a983a9409840632080a384936052809184715371a041504187a3527375a1a471a371 3 7 (-20688045019044) box27686_27_gram673 box27686_27_gram676
private theorem box27686_27_gram672_checked : box27686_27_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram672_run box27686_27_gram672_left_eq box27686_27_gram672_right_eq box27686_27_gram673_checked box27686_27_gram676_checked

private def box27686_27_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram671_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471))).map Grid.toRows)
private def box27686_27_gram677_run0 : Option (Grid 12) := box27686_27_gram677_run0Rows.map Grid.ofRows
private theorem box27686_27_gram677_run0_eq : (box27686_27_gram671_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471)) = box27686_27_gram677_run0 := by decide +kernel

private theorem box27686_27_gram677_run : box27686_27_gram671_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471) = box27686_27_gram677_run0 :=
  box27686_27_gram677_run0_eq

private def box27686_27_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram677_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram677_left : Option (Grid 12) := box27686_27_gram677_leftRows.map Grid.ofRows
private theorem box27686_27_gram677_left_eq : splitChild? row27686Orientation.signs box27686_27_gram677_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram677_left := by decide +kernel

private def box27686_27_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram677_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram677_right : Option (Grid 12) := box27686_27_gram677_rightRows.map Grid.ofRows
private theorem box27686_27_gram677_right_eq : splitChild? row27686Orientation.signs box27686_27_gram677_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram677_right := by decide +kernel

private def box27686_27_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram677_left.bind (run row27686Orientation.signs 13 0x76536371763263526052527350314031327075a3537143717031))).map Grid.toRows)
private def box27686_27_gram678_run0 : Option (Grid 12) := box27686_27_gram678_run0Rows.map Grid.ofRows
private theorem box27686_27_gram678_run0_eq : (box27686_27_gram677_left.bind (run row27686Orientation.signs 13 0x76536371763263526052527350314031327075a3537143717031)) = box27686_27_gram678_run0 := by decide +kernel

private theorem box27686_27_gram678_run : box27686_27_gram677_left.bind (run row27686Orientation.signs 13 0x76536371763263526052527350314031327075a3537143717031) = box27686_27_gram678_run0 :=
  box27686_27_gram678_run0_eq

private def box27686_27_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram678_run0 0 0 1 7 (-90355988240426) false).map Grid.toRows)
private def box27686_27_gram678_left : Option (Grid 12) := box27686_27_gram678_leftRows.map Grid.ofRows
private theorem box27686_27_gram678_left_eq : splitChild? row27686Orientation.signs box27686_27_gram678_run0 0 0 1 7 (-90355988240426) false = box27686_27_gram678_left := by decide +kernel

private def box27686_27_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram678_run0 0 0 1 7 (-90355988240426) true).map Grid.toRows)
private def box27686_27_gram678_right : Option (Grid 12) := box27686_27_gram678_rightRows.map Grid.ofRows
private theorem box27686_27_gram678_right_eq : splitChild? row27686Orientation.signs box27686_27_gram678_run0 0 0 1 7 (-90355988240426) true = box27686_27_gram678_right := by decide +kernel

private def box27686_27_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram678_left.bind (run row27686Orientation.signs 32 0x769397537653956296526352529692a396739573a2735273765363527632537197413270a9409740961061a575a35273a073a653914390436072635275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_27_gram679_run0 : Option (Grid 12) := box27686_27_gram679_run0Rows.map Grid.ofRows
private theorem box27686_27_gram679_run0_eq : (box27686_27_gram678_left.bind (run row27686Orientation.signs 32 0x769397537653956296526352529692a396739573a2735273765363527632537197413270a9409740961061a575a35273a073a653914390436072635275a1a471a37163715371437197317031)) = box27686_27_gram679_run0 := by decide +kernel

private def box27686_27_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram679_run0.bind (run row27686Orientation.signs 6 0x769397537653956296526352))).map Grid.toRows)
private def box27686_27_gram679_run32 : Option (Grid 12) := box27686_27_gram679_run32Rows.map Grid.ofRows
private theorem box27686_27_gram679_run32_eq : (box27686_27_gram679_run0.bind (run row27686Orientation.signs 6 0x769397537653956296526352)) = box27686_27_gram679_run32 := by decide +kernel

private theorem box27686_27_gram679_run : box27686_27_gram678_left.bind (run row27686Orientation.signs 38 0x769397537653956296526352529692a396739573a2735273765363527632537197413270a9409740961061a575a35273a073a653914390436072635275a1a471a37163715371437197317031) = box27686_27_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x769397537653956296526352529692a396739573a2735273765363527632537197413270a9409740961061a575a35273a073a653914390436072635275a1a471a37163715371437197317031 box27686_27_gram679_run0_eq (box27686_27_gram679_run32_eq)

def box27686_27_gram679 : Tree 12 := .close 38 0x769397537653956296526352529692a396739573a2735273765363527632537197413270a9409740961061a575a35273a073a653914390436072635275a1a471a37163715371437197317031
private theorem box27686_27_gram679_checked : box27686_27_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram679_run (by decide +kernel)

private def box27686_27_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram678_right.bind (run row27686Orientation.signs 32 0x9174915454939753956296525471529696a392a39573a2735273a65363523270a94097409540961061a5a6755273a0735073a6539143904375a1a4715471a37163715371437197317031))).map Grid.toRows)
private def box27686_27_gram680_run0 : Option (Grid 12) := box27686_27_gram680_run0Rows.map Grid.ofRows
private theorem box27686_27_gram680_run0_eq : (box27686_27_gram678_right.bind (run row27686Orientation.signs 32 0x9174915454939753956296525471529696a392a39573a2735273a65363523270a94097409540961061a5a6755273a0735073a6539143904375a1a4715471a37163715371437197317031)) = box27686_27_gram680_run0 := by decide +kernel

private def box27686_27_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram680_run0.bind (run row27686Orientation.signs 5 0x91749154549397539562))).map Grid.toRows)
private def box27686_27_gram680_run32 : Option (Grid 12) := box27686_27_gram680_run32Rows.map Grid.ofRows
private theorem box27686_27_gram680_run32_eq : (box27686_27_gram680_run0.bind (run row27686Orientation.signs 5 0x91749154549397539562)) = box27686_27_gram680_run32 := by decide +kernel

private theorem box27686_27_gram680_run : box27686_27_gram678_right.bind (run row27686Orientation.signs 37 0x9174915454939753956296525471529696a392a39573a2735273a65363523270a94097409540961061a5a6755273a0735073a6539143904375a1a4715471a37163715371437197317031) = box27686_27_gram680_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9174915454939753956296525471529696a392a39573a2735273a65363523270a94097409540961061a5a6755273a0735073a6539143904375a1a4715471a37163715371437197317031 box27686_27_gram680_run0_eq (box27686_27_gram680_run32_eq)

def box27686_27_gram680 : Tree 12 := .close 37 0x9174915454939753956296525471529696a392a39573a2735273a65363523270a94097409540961061a5a6755273a0735073a6539143904375a1a4715471a37163715371437197317031
private theorem box27686_27_gram680_checked : box27686_27_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram678_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram680_run (by decide +kernel)

def box27686_27_gram678 : Tree 12 := .split 13 0x76536371763263526052527350314031327075a3537143717031 1 7 (-90355988240426) box27686_27_gram679 box27686_27_gram680
private theorem box27686_27_gram678_checked : box27686_27_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram677_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram678_run box27686_27_gram678_left_eq box27686_27_gram678_right_eq box27686_27_gram679_checked box27686_27_gram680_checked

private def box27686_27_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram677_right.bind (run row27686Orientation.signs 15 0x60527632a94098408493527380738471327087a3a0736352a37170313270))).map Grid.toRows)
private def box27686_27_gram681_run0 : Option (Grid 12) := box27686_27_gram681_run0Rows.map Grid.ofRows
private theorem box27686_27_gram681_run0_eq : (box27686_27_gram677_right.bind (run row27686Orientation.signs 15 0x60527632a94098408493527380738471327087a3a0736352a37170313270)) = box27686_27_gram681_run0 := by decide +kernel

private theorem box27686_27_gram681_run : box27686_27_gram677_right.bind (run row27686Orientation.signs 15 0x60527632a94098408493527380738471327087a3a0736352a37170313270) = box27686_27_gram681_run0 :=
  box27686_27_gram681_run0_eq

private def box27686_27_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram681_run0 0 0 1 7 (-90355988240426) false).map Grid.toRows)
private def box27686_27_gram681_left : Option (Grid 12) := box27686_27_gram681_leftRows.map Grid.ofRows
private theorem box27686_27_gram681_left_eq : splitChild? row27686Orientation.signs box27686_27_gram681_run0 0 0 1 7 (-90355988240426) false = box27686_27_gram681_left := by decide +kernel

private def box27686_27_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram681_run0 0 0 1 7 (-90355988240426) true).map Grid.toRows)
private def box27686_27_gram681_right : Option (Grid 12) := box27686_27_gram681_rightRows.map Grid.ofRows
private theorem box27686_27_gram681_right_eq : splitChild? row27686Orientation.signs box27686_27_gram681_run0 0 0 1 7 (-90355988240426) true = box27686_27_gram681_right := by decide +kernel

private def box27686_27_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram681_left.bind (run row27686Orientation.signs 30 0x926595629652529696a392a39573a2735273635296703270a9409740a67597a375a390a3a9835273a073a6537653635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_27_gram682_run0 : Option (Grid 12) := box27686_27_gram682_run0Rows.map Grid.ofRows
private theorem box27686_27_gram682_run0_eq : (box27686_27_gram681_left.bind (run row27686Orientation.signs 30 0x926595629652529696a392a39573a2735273635296703270a9409740a67597a375a390a3a9835273a073a6537653635275a1a471a371637153717031)) = box27686_27_gram682_run0 := by decide +kernel

private theorem box27686_27_gram682_run : box27686_27_gram681_left.bind (run row27686Orientation.signs 30 0x926595629652529696a392a39573a2735273635296703270a9409740a67597a375a390a3a9835273a073a6537653635275a1a471a371637153717031) = box27686_27_gram682_run0 :=
  box27686_27_gram682_run0_eq

def box27686_27_gram682 : Tree 12 := .close 30 0x926595629652529696a392a39573a2735273635296703270a9409740a67597a375a390a3a9835273a073a6537653635275a1a471a371637153717031
private theorem box27686_27_gram682_checked : box27686_27_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram682_run (by decide +kernel)

private def box27686_27_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram681_right.bind (run row27686Orientation.signs 32 0x906160216190916060a996b898b696a561a5a67590a3a69398739573956263526052763253715031a62196218621a9409740961086b961a575a392a390a39873a2738273527381732173a653635287a196715371974140313270a9409740914061a597a387a375a390a3a98352738173a073a65376539143635287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram683_run0 : Option (Grid 12) := box27686_27_gram683_run0Rows.map Grid.ofRows
private theorem box27686_27_gram683_run0_eq : (box27686_27_gram681_right.bind (run row27686Orientation.signs 32 0x906160216190916060a996b898b696a561a5a67590a3a69398739573956263526052763253715031a62196218621a9409740961086b961a575a392a390a39873a2738273527381732173a653635287a196715371974140313270a9409740914061a597a387a375a390a3a98352738173a073a65376539143635287a175a1a471a3716371537143717031)) = box27686_27_gram683_run0 := by decide +kernel

private def box27686_27_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram683_run0.bind (run row27686Orientation.signs 32 0x906160216190916060a996b898b696a561a5a67590a3a69398739573956263526052763253715031a62196218621a9409740961086b961a575a392a390a39873a2738273527381732173))).map Grid.toRows)
private def box27686_27_gram683_run32 : Option (Grid 12) := box27686_27_gram683_run32Rows.map Grid.ofRows
private theorem box27686_27_gram683_run32_eq : (box27686_27_gram683_run0.bind (run row27686Orientation.signs 32 0x906160216190916060a996b898b696a561a5a67590a3a69398739573956263526052763253715031a62196218621a9409740961086b961a575a392a390a39873a2738273527381732173)) = box27686_27_gram683_run32 := by decide +kernel

private def box27686_27_gram683_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram683_run32.bind (run row27686Orientation.signs 5 0x906160216190916060a9))).map Grid.toRows)
private def box27686_27_gram683_run64 : Option (Grid 12) := box27686_27_gram683_run64Rows.map Grid.ofRows
private theorem box27686_27_gram683_run64_eq : (box27686_27_gram683_run32.bind (run row27686Orientation.signs 5 0x906160216190916060a9)) = box27686_27_gram683_run64 := by decide +kernel

private theorem box27686_27_gram683_run : box27686_27_gram681_right.bind (run row27686Orientation.signs 69 0x906160216190916060a996b898b696a561a5a67590a3a69398739573956263526052763253715031a62196218621a9409740961086b961a575a392a390a39873a2738273527381732173a653635287a196715371974140313270a9409740914061a597a387a375a390a3a98352738173a073a65376539143635287a175a1a471a3716371537143717031) = box27686_27_gram683_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x906160216190916060a996b898b696a561a5a67590a3a69398739573956263526052763253715031a62196218621a9409740961086b961a575a392a390a39873a2738273527381732173a653635287a196715371974140313270a9409740914061a597a387a375a390a3a98352738173a073a65376539143635287a175a1a471a3716371537143717031 box27686_27_gram683_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x906160216190916060a996b898b696a561a5a67590a3a69398739573956263526052763253715031a62196218621a9409740961086b961a575a392a390a39873a2738273527381732173 box27686_27_gram683_run32_eq (box27686_27_gram683_run64_eq))

def box27686_27_gram683 : Tree 12 := .close 69 0x906160216190916060a996b898b696a561a5a67590a3a69398739573956263526052763253715031a62196218621a9409740961086b961a575a392a390a39873a2738273527381732173a653635287a196715371974140313270a9409740914061a597a387a375a390a3a98352738173a073a65376539143635287a175a1a471a3716371537143717031
private theorem box27686_27_gram683_checked : box27686_27_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram683_run (by decide +kernel)

def box27686_27_gram681 : Tree 12 := .split 15 0x60527632a94098408493527380738471327087a3a0736352a37170313270 1 7 (-90355988240426) box27686_27_gram682 box27686_27_gram683
private theorem box27686_27_gram681_checked : box27686_27_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram677_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram681_run box27686_27_gram681_left_eq box27686_27_gram681_right_eq box27686_27_gram682_checked box27686_27_gram683_checked

def box27686_27_gram677 : Tree 12 := .split 6 0x632060525273507375a1a471 3 7 (-20688045019044) box27686_27_gram678 box27686_27_gram681
private theorem box27686_27_gram677_checked : box27686_27_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram677_run box27686_27_gram677_left_eq box27686_27_gram677_right_eq box27686_27_gram678_checked box27686_27_gram681_checked

def box27686_27_gram671 : Tree 12 := .split 11 0x843140313270a0739853954391435471537143717031 1 10 (129705310144092) box27686_27_gram672 box27686_27_gram677
theorem box27686_27_gram671_checked : box27686_27_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram670_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram671_run box27686_27_gram671_left_eq box27686_27_gram671_right_eq box27686_27_gram672_checked box27686_27_gram677_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
