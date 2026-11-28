module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram667_left.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_26_gram668_run0 : Option (Grid 12) := box27686_26_gram668_run0Rows.map Grid.ofRows
private theorem box27686_26_gram668_run0_eq : (box27686_26_gram667_left.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_26_gram668_run0 := by decide +kernel

private theorem box27686_26_gram668_run : box27686_26_gram667_left.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_26_gram668_run0 :=
  box27686_26_gram668_run0_eq

private def box27686_26_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram668_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram668_left : Option (Grid 12) := box27686_26_gram668_leftRows.map Grid.ofRows
private theorem box27686_26_gram668_left_eq : splitChild? row27686Orientation.signs box27686_26_gram668_run0 0 0 1 10 (129440497827532) false = box27686_26_gram668_left := by decide +kernel

private def box27686_26_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram668_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram668_right : Option (Grid 12) := box27686_26_gram668_rightRows.map Grid.ofRows
private theorem box27686_26_gram668_right_eq : splitChild? row27686Orientation.signs box27686_26_gram668_run0 0 0 1 10 (129440497827532) true = box27686_26_gram668_right := by decide +kernel

private def box27686_26_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram668_left.bind (run row27686Orientation.signs 27 0x87418493a9409840632087a38493817380736052847154715371a341a04184a787a35273a07350739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram669_run0 : Option (Grid 12) := box27686_26_gram669_run0Rows.map Grid.ofRows
private theorem box27686_26_gram669_run0_eq : (box27686_26_gram668_left.bind (run row27686Orientation.signs 27 0x87418493a9409840632087a38493817380736052847154715371a341a04184a787a35273a07350739853954387a175a154a1a471a371)) = box27686_26_gram669_run0 := by decide +kernel

private theorem box27686_26_gram669_run : box27686_26_gram668_left.bind (run row27686Orientation.signs 27 0x87418493a9409840632087a38493817380736052847154715371a341a04184a787a35273a07350739853954387a175a154a1a471a371) = box27686_26_gram669_run0 :=
  box27686_26_gram669_run0_eq

private def box27686_26_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram669_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram669_left : Option (Grid 12) := box27686_26_gram669_leftRows.map Grid.ofRows
private theorem box27686_26_gram669_left_eq : splitChild? row27686Orientation.signs box27686_26_gram669_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram669_left := by decide +kernel

private def box27686_26_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram669_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram669_right : Option (Grid 12) := box27686_26_gram669_rightRows.map Grid.ofRows
private theorem box27686_26_gram669_right_eq : splitChild? row27686Orientation.signs box27686_26_gram669_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram669_right := by decide +kernel

private def box27686_26_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram669_left.bind (run row27686Orientation.signs 32 0x529696a5a693956296a1637196b8a67592a398738621a9409740914061a595749174a2738273527381732173a653635287414031327097a387a390a38493a98352738173a073a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram670_run0 : Option (Grid 12) := box27686_26_gram670_run0Rows.map Grid.ofRows
private theorem box27686_26_gram670_run0_eq : (box27686_26_gram669_left.bind (run row27686Orientation.signs 32 0x529696a5a693956296a1637196b8a67592a398738621a9409740914061a595749174a2738273527381732173a653635287414031327097a387a390a38493a98352738173a073a3715371437170313270)) = box27686_26_gram670_run0 := by decide +kernel

private def box27686_26_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram670_run0.bind (run row27686Orientation.signs 8 0x529696a5a693956296a1637196b8a675))).map Grid.toRows)
private def box27686_26_gram670_run32 : Option (Grid 12) := box27686_26_gram670_run32Rows.map Grid.ofRows
private theorem box27686_26_gram670_run32_eq : (box27686_26_gram670_run0.bind (run row27686Orientation.signs 8 0x529696a5a693956296a1637196b8a675)) = box27686_26_gram670_run32 := by decide +kernel

private theorem box27686_26_gram670_run : box27686_26_gram669_left.bind (run row27686Orientation.signs 40 0x529696a5a693956296a1637196b8a67592a398738621a9409740914061a595749174a2738273527381732173a653635287414031327097a387a390a38493a98352738173a073a3715371437170313270) = box27686_26_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x529696a5a693956296a1637196b8a67592a398738621a9409740914061a595749174a2738273527381732173a653635287414031327097a387a390a38493a98352738173a073a3715371437170313270 box27686_26_gram670_run0_eq (box27686_26_gram670_run32_eq)

def box27686_26_gram670 : Tree 12 := .close 40 0x529696a5a693956296a1637196b8a67592a398738621a9409740914061a595749174a2738273527381732173a653635287414031327097a387a390a38493a98352738173a073a3715371437170313270
private theorem box27686_26_gram670_checked : box27686_26_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram669_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram670_run (by decide +kernel)

private def box27686_26_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram669_right.bind (run row27686Orientation.signs 32 0x9265957454939673975376929562763296819671862186b963b996b8b39861a592a398738173a6536352967187418621a940974061a591749783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a371437170313270))).map Grid.toRows)
private def box27686_26_gram671_run0 : Option (Grid 12) := box27686_26_gram671_run0Rows.map Grid.ofRows
private theorem box27686_26_gram671_run0_eq : (box27686_26_gram669_right.bind (run row27686Orientation.signs 32 0x9265957454939673975376929562763296819671862186b963b996b8b39861a592a398738173a6536352967187418621a940974061a591749783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a371437170313270)) = box27686_26_gram671_run0 := by decide +kernel

private def box27686_26_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram671_run0.bind (run row27686Orientation.signs 20 0x9265957454939673975376929562763296819671862186b963b996b8b39861a592a398738173a653))).map Grid.toRows)
private def box27686_26_gram671_run32 : Option (Grid 12) := box27686_26_gram671_run32Rows.map Grid.ofRows
private theorem box27686_26_gram671_run32_eq : (box27686_26_gram671_run0.bind (run row27686Orientation.signs 20 0x9265957454939673975376929562763296819671862186b963b996b8b39861a592a398738173a653)) = box27686_26_gram671_run32 := by decide +kernel

private theorem box27686_26_gram671_run : box27686_26_gram669_right.bind (run row27686Orientation.signs 52 0x9265957454939673975376929562763296819671862186b963b996b8b39861a592a398738173a6536352967187418621a940974061a591749783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a371437170313270) = box27686_26_gram671_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x9265957454939673975376929562763296819671862186b963b996b8b39861a592a398738173a6536352967187418621a940974061a591749783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a371437170313270 box27686_26_gram671_run0_eq (box27686_26_gram671_run32_eq)

def box27686_26_gram671 : Tree 12 := .close 52 0x9265957454939673975376929562763296819671862186b963b996b8b39861a592a398738173a6536352967187418621a940974061a591749783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a371437170313270
private theorem box27686_26_gram671_checked : box27686_26_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram669_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram671_run (by decide +kernel)

def box27686_26_gram669 : Tree 12 := .split 27 0x87418493a9409840632087a38493817380736052847154715371a341a04184a787a35273a07350739853954387a175a154a1a471a371 3 7 (-9372321647120) box27686_26_gram670 box27686_26_gram671
private theorem box27686_26_gram669_checked : box27686_26_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram668_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram669_run box27686_26_gram669_left_eq box27686_26_gram669_right_eq box27686_26_gram670_checked box27686_26_gram671_checked

private def box27686_26_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram668_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram672_run0 : Option (Grid 12) := box27686_26_gram672_run0Rows.map Grid.ofRows
private theorem box27686_26_gram672_run0_eq : (box27686_26_gram668_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371)) = box27686_26_gram672_run0 := by decide +kernel

private theorem box27686_26_gram672_run : box27686_26_gram668_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371) = box27686_26_gram672_run0 :=
  box27686_26_gram672_run0_eq

private def box27686_26_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram672_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram672_left : Option (Grid 12) := box27686_26_gram672_leftRows.map Grid.ofRows
private theorem box27686_26_gram672_left_eq : splitChild? row27686Orientation.signs box27686_26_gram672_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram672_left := by decide +kernel

private def box27686_26_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram672_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram672_right : Option (Grid 12) := box27686_26_gram672_rightRows.map Grid.ofRows
private theorem box27686_26_gram672_right_eq : splitChild? row27686Orientation.signs box27686_26_gram672_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram672_right := by decide +kernel

private def box27686_26_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram672_left.bind (run row27686Orientation.signs 22 0x7632a940984063526052503184935273807384715371a05140313270984087a375a384938073a37143717031))).map Grid.toRows)
private def box27686_26_gram673_run0 : Option (Grid 12) := box27686_26_gram673_run0Rows.map Grid.ofRows
private theorem box27686_26_gram673_run0_eq : (box27686_26_gram672_left.bind (run row27686Orientation.signs 22 0x7632a940984063526052503184935273807384715371a05140313270984087a375a384938073a37143717031)) = box27686_26_gram673_run0 := by decide +kernel

private theorem box27686_26_gram673_run : box27686_26_gram672_left.bind (run row27686Orientation.signs 22 0x7632a940984063526052503184935273807384715371a05140313270984087a375a384938073a37143717031) = box27686_26_gram673_run0 :=
  box27686_26_gram673_run0_eq

private def box27686_26_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram673_run0 0 0 1 7 (-89933002526627) false).map Grid.toRows)
private def box27686_26_gram673_left : Option (Grid 12) := box27686_26_gram673_leftRows.map Grid.ofRows
private theorem box27686_26_gram673_left_eq : splitChild? row27686Orientation.signs box27686_26_gram673_run0 0 0 1 7 (-89933002526627) false = box27686_26_gram673_left := by decide +kernel

private def box27686_26_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram673_run0 0 0 1 7 (-89933002526627) true).map Grid.toRows)
private def box27686_26_gram673_right : Option (Grid 12) := box27686_26_gram673_rightRows.map Grid.ofRows
private theorem box27686_26_gram673_right_eq : splitChild? row27686Orientation.signs box27686_26_gram673_run0 0 0 1 7 (-89933002526627) true = box27686_26_gram673_right := by decide +kernel

private def box27686_26_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram673_left.bind (run row27686Orientation.signs 32 0x549395629652529692a396739573a2735273769263525471537192a096703270a940974097a375a392a390a3a983a2735273a073765375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram674_run0 : Option (Grid 12) := box27686_26_gram674_run0Rows.map Grid.ofRows
private theorem box27686_26_gram674_run0_eq : (box27686_26_gram673_left.bind (run row27686Orientation.signs 32 0x549395629652529692a396739573a2735273769263525471537192a096703270a940974097a375a392a390a3a983a2735273a073765375a1a471a3716371537143717031)) = box27686_26_gram674_run0 := by decide +kernel

private def box27686_26_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram674_run0.bind (run row27686Orientation.signs 2 0x54939562))).map Grid.toRows)
private def box27686_26_gram674_run32 : Option (Grid 12) := box27686_26_gram674_run32Rows.map Grid.ofRows
private theorem box27686_26_gram674_run32_eq : (box27686_26_gram674_run0.bind (run row27686Orientation.signs 2 0x54939562)) = box27686_26_gram674_run32 := by decide +kernel

private theorem box27686_26_gram674_run : box27686_26_gram673_left.bind (run row27686Orientation.signs 34 0x549395629652529692a396739573a2735273769263525471537192a096703270a940974097a375a392a390a3a983a2735273a073765375a1a471a3716371537143717031) = box27686_26_gram674_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x549395629652529692a396739573a2735273769263525471537192a096703270a940974097a375a392a390a3a983a2735273a073765375a1a471a3716371537143717031 box27686_26_gram674_run0_eq (box27686_26_gram674_run32_eq)

def box27686_26_gram674 : Tree 12 := .close 34 0x549395629652529692a396739573a2735273769263525471537192a096703270a940974097a375a392a390a3a983a2735273a073765375a1a471a3716371537143717031
private theorem box27686_26_gram674_checked : box27686_26_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram673_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram674_run (by decide +kernel)

private def box27686_26_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram673_right.bind (run row27686Orientation.signs 32 0x529696a5a693956263529571a940974096a392a3a273527340313270a940961061a5a67597a375a390a3a983a073a653914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram675_run0 : Option (Grid 12) := box27686_26_gram675_run0Rows.map Grid.ofRows
private theorem box27686_26_gram675_run0_eq : (box27686_26_gram673_right.bind (run row27686Orientation.signs 32 0x529696a5a693956263529571a940974096a392a3a273527340313270a940961061a5a67597a375a390a3a983a073a653914375a1a471a3716371537143717031)) = box27686_26_gram675_run0 := by decide +kernel

private theorem box27686_26_gram675_run : box27686_26_gram673_right.bind (run row27686Orientation.signs 32 0x529696a5a693956263529571a940974096a392a3a273527340313270a940961061a5a67597a375a390a3a983a073a653914375a1a471a3716371537143717031) = box27686_26_gram675_run0 :=
  box27686_26_gram675_run0_eq

def box27686_26_gram675 : Tree 12 := .close 32 0x529696a5a693956263529571a940974096a392a3a273527340313270a940961061a5a67597a375a390a3a983a073a653914375a1a471a3716371537143717031
private theorem box27686_26_gram675_checked : box27686_26_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram673_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram675_run (by decide +kernel)

def box27686_26_gram673 : Tree 12 := .split 22 0x7632a940984063526052503184935273807384715371a05140313270984087a375a384938073a37143717031 1 7 (-89933002526627) box27686_26_gram674 box27686_26_gram675
private theorem box27686_26_gram673_checked : box27686_26_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram673_run box27686_26_gram673_left_eq box27686_26_gram673_right_eq box27686_26_gram674_checked box27686_26_gram675_checked

private def box27686_26_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram672_right.bind (run row27686Orientation.signs 15 0xa940984084935273807384715371a0514031327087a375a3a37143717031))).map Grid.toRows)
private def box27686_26_gram676_run0 : Option (Grid 12) := box27686_26_gram676_run0Rows.map Grid.ofRows
private theorem box27686_26_gram676_run0_eq : (box27686_26_gram672_right.bind (run row27686Orientation.signs 15 0xa940984084935273807384715371a0514031327087a375a3a37143717031)) = box27686_26_gram676_run0 := by decide +kernel

private theorem box27686_26_gram676_run : box27686_26_gram672_right.bind (run row27686Orientation.signs 15 0xa940984084935273807384715371a0514031327087a375a3a37143717031) = box27686_26_gram676_run0 :=
  box27686_26_gram676_run0_eq

private def box27686_26_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram676_run0 0 0 1 7 (-89933002526627) false).map Grid.toRows)
private def box27686_26_gram676_left : Option (Grid 12) := box27686_26_gram676_leftRows.map Grid.ofRows
private theorem box27686_26_gram676_left_eq : splitChild? row27686Orientation.signs box27686_26_gram676_run0 0 0 1 7 (-89933002526627) false = box27686_26_gram676_left := by decide +kernel

private def box27686_26_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram676_run0 0 0 1 7 (-89933002526627) true).map Grid.toRows)
private def box27686_26_gram676_right : Option (Grid 12) := box27686_26_gram676_rightRows.map Grid.ofRows
private theorem box27686_26_gram676_right_eq : splitChild? row27686Orientation.signs box27686_26_gram676_run0 0 0 1 7 (-89933002526627) true = box27686_26_gram676_right := by decide +kernel

private def box27686_26_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram676_left.bind (run row27686Orientation.signs 32 0x865285325371826186b996b8529661a575a392a39873967395738273527381732173a6537692635276329671957153718741862192a082703270a9409740914061a597a387a375a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram677_run0 : Option (Grid 12) := box27686_26_gram677_run0Rows.map Grid.ofRows
private theorem box27686_26_gram677_run0_eq : (box27686_26_gram676_left.bind (run row27686Orientation.signs 32 0x865285325371826186b996b8529661a575a392a39873967395738273527381732173a6537692635276329671957153718741862192a082703270a9409740914061a597a387a375a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031)) = box27686_26_gram677_run0 := by decide +kernel

private def box27686_26_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram677_run0.bind (run row27686Orientation.signs 27 0x865285325371826186b996b8529661a575a392a39873967395738273527381732173a6537692635276329671957153718741862192a0))).map Grid.toRows)
private def box27686_26_gram677_run32 : Option (Grid 12) := box27686_26_gram677_run32Rows.map Grid.ofRows
private theorem box27686_26_gram677_run32_eq : (box27686_26_gram677_run0.bind (run row27686Orientation.signs 27 0x865285325371826186b996b8529661a575a392a39873967395738273527381732173a6537692635276329671957153718741862192a0)) = box27686_26_gram677_run32 := by decide +kernel

private theorem box27686_26_gram677_run : box27686_26_gram676_left.bind (run row27686Orientation.signs 59 0x865285325371826186b996b8529661a575a392a39873967395738273527381732173a6537692635276329671957153718741862192a082703270a9409740914061a597a387a375a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031) = box27686_26_gram677_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x865285325371826186b996b8529661a575a392a39873967395738273527381732173a6537692635276329671957153718741862192a082703270a9409740914061a597a387a375a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031 box27686_26_gram677_run0_eq (box27686_26_gram677_run32_eq)

def box27686_26_gram677 : Tree 12 := .close 59 0x865285325371826186b996b8529661a575a392a39873967395738273527381732173a6537692635276329671957153718741862192a082703270a9409740914061a597a387a375a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031
private theorem box27686_26_gram677_checked : box27686_26_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram676_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram677_run (by decide +kernel)

private def box27686_26_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram676_right.bind (run row27686Orientation.signs 32 0x529696529671957176219740914061a592a3a27352732173a6537692635240313270a940974097a375a392a390a3a983a273a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram678_run0 : Option (Grid 12) := box27686_26_gram678_run0Rows.map Grid.ofRows
private theorem box27686_26_gram678_run0_eq : (box27686_26_gram676_right.bind (run row27686Orientation.signs 32 0x529696529671957176219740914061a592a3a27352732173a6537692635240313270a940974097a375a392a390a3a983a273a073914375a1a471a371537143717031)) = box27686_26_gram678_run0 := by decide +kernel

private def box27686_26_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram678_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_26_gram678_run32 : Option (Grid 12) := box27686_26_gram678_run32Rows.map Grid.ofRows
private theorem box27686_26_gram678_run32_eq : (box27686_26_gram678_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_26_gram678_run32 := by decide +kernel

private theorem box27686_26_gram678_run : box27686_26_gram676_right.bind (run row27686Orientation.signs 33 0x529696529671957176219740914061a592a3a27352732173a6537692635240313270a940974097a375a392a390a3a983a273a073914375a1a471a371537143717031) = box27686_26_gram678_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696529671957176219740914061a592a3a27352732173a6537692635240313270a940974097a375a392a390a3a983a273a073914375a1a471a371537143717031 box27686_26_gram678_run0_eq (box27686_26_gram678_run32_eq)

def box27686_26_gram678 : Tree 12 := .close 33 0x529696529671957176219740914061a592a3a27352732173a6537692635240313270a940974097a375a392a390a3a983a273a073914375a1a471a371537143717031
private theorem box27686_26_gram678_checked : box27686_26_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram676_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram678_run (by decide +kernel)

def box27686_26_gram676 : Tree 12 := .split 15 0xa940984084935273807384715371a0514031327087a375a3a37143717031 1 7 (-89933002526627) box27686_26_gram677 box27686_26_gram678
private theorem box27686_26_gram676_checked : box27686_26_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram676_run box27686_26_gram676_left_eq box27686_26_gram676_right_eq box27686_26_gram677_checked box27686_26_gram678_checked

def box27686_26_gram672 : Tree 12 := .split 13 0x6320605284a787a3527350739853954387a175a154a1a471a371 3 7 (-9372321647120) box27686_26_gram673 box27686_26_gram676
private theorem box27686_26_gram672_checked : box27686_26_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram668_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram672_run box27686_26_gram672_left_eq box27686_26_gram672_right_eq box27686_26_gram673_checked box27686_26_gram676_checked

def box27686_26_gram668 : Tree 12 := .split 5 0x40313270537143717031 1 10 (129440497827532) box27686_26_gram669 box27686_26_gram672
theorem box27686_26_gram668_checked : box27686_26_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram667_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram668_run box27686_26_gram668_left_eq box27686_26_gram668_right_eq box27686_26_gram669_checked box27686_26_gram672_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
