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
private def box27686_27_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram697_left.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_27_gram698_run0 : Option (Grid 12) := box27686_27_gram698_run0Rows.map Grid.ofRows
private theorem box27686_27_gram698_run0_eq : (box27686_27_gram697_left.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_27_gram698_run0 := by decide +kernel

private theorem box27686_27_gram698_run : box27686_27_gram697_left.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_27_gram698_run0 :=
  box27686_27_gram698_run0_eq

private def box27686_27_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram698_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram698_left : Option (Grid 12) := box27686_27_gram698_leftRows.map Grid.ofRows
private theorem box27686_27_gram698_left_eq : splitChild? row27686Orientation.signs box27686_27_gram698_run0 0 0 1 10 (129705310144092) false = box27686_27_gram698_left := by decide +kernel

private def box27686_27_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram698_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram698_right : Option (Grid 12) := box27686_27_gram698_rightRows.map Grid.ofRows
private theorem box27686_27_gram698_right_eq : splitChild? row27686Orientation.signs box27686_27_gram698_run0 0 0 1 10 (129705310144092) true = box27686_27_gram698_right := by decide +kernel

private def box27686_27_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram698_left.bind (run row27686Orientation.signs 32 0x5273705187413270a94084938173507370519840632087a384938073507398539543605285718471547153717051a341a04184a787a35273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram699_run0 : Option (Grid 12) := box27686_27_gram699_run0Rows.map Grid.ofRows
private theorem box27686_27_gram699_run0_eq : (box27686_27_gram698_left.bind (run row27686Orientation.signs 32 0x5273705187413270a94084938173507370519840632087a384938073507398539543605285718471547153717051a341a04184a787a35273a073507387a175a1a471a371)) = box27686_27_gram699_run0 := by decide +kernel

private def box27686_27_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram699_run0.bind (run row27686Orientation.signs 2 0x52737051))).map Grid.toRows)
private def box27686_27_gram699_run32 : Option (Grid 12) := box27686_27_gram699_run32Rows.map Grid.ofRows
private theorem box27686_27_gram699_run32_eq : (box27686_27_gram699_run0.bind (run row27686Orientation.signs 2 0x52737051)) = box27686_27_gram699_run32 := by decide +kernel

private theorem box27686_27_gram699_run : box27686_27_gram698_left.bind (run row27686Orientation.signs 34 0x5273705187413270a94084938173507370519840632087a384938073507398539543605285718471547153717051a341a04184a787a35273a073507387a175a1a471a371) = box27686_27_gram699_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x5273705187413270a94084938173507370519840632087a384938073507398539543605285718471547153717051a341a04184a787a35273a073507387a175a1a471a371 box27686_27_gram699_run0_eq (box27686_27_gram699_run32_eq)

private def box27686_27_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram699_run32 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram699_left : Option (Grid 12) := box27686_27_gram699_leftRows.map Grid.ofRows
private theorem box27686_27_gram699_left_eq : splitChild? row27686Orientation.signs box27686_27_gram699_run32 0 0 3 7 (-8911222923936) false = box27686_27_gram699_left := by decide +kernel

private def box27686_27_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram699_run32 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram699_right : Option (Grid 12) := box27686_27_gram699_rightRows.map Grid.ofRows
private theorem box27686_27_gram699_right_eq : splitChild? row27686Orientation.signs box27686_27_gram699_run32 0 0 3 7 (-8911222923936) true = box27686_27_gram699_right := by decide +kernel

private def box27686_27_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram699_left.bind (run row27686Orientation.signs 32 0x86919681862186b996b898b696a561a5a6939562862186b996b88273817396a163718741862186b996b861a5a67592a39873827391738173a6536352763296a1847187418621a940974061a5a675957491749783a2738273527381732173a653635276328471874197314031327087a390a38493a98352738173a07391436352a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram700_run0 : Option (Grid 12) := box27686_27_gram700_run0Rows.map Grid.ofRows
private theorem box27686_27_gram700_run0_eq : (box27686_27_gram699_left.bind (run row27686Orientation.signs 32 0x86919681862186b996b898b696a561a5a6939562862186b996b88273817396a163718741862186b996b861a5a67592a39873827391738173a6536352763296a1847187418621a940974061a5a675957491749783a2738273527381732173a653635276328471874197314031327087a390a38493a98352738173a07391436352a3715371437170313270)) = box27686_27_gram700_run0 := by decide +kernel

private def box27686_27_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram700_run0.bind (run row27686Orientation.signs 32 0x86919681862186b996b898b696a561a5a6939562862186b996b88273817396a163718741862186b996b861a5a67592a39873827391738173a6536352763296a1847187418621a9409740))).map Grid.toRows)
private def box27686_27_gram700_run32 : Option (Grid 12) := box27686_27_gram700_run32Rows.map Grid.ofRows
private theorem box27686_27_gram700_run32_eq : (box27686_27_gram700_run0.bind (run row27686Orientation.signs 32 0x86919681862186b996b898b696a561a5a6939562862186b996b88273817396a163718741862186b996b861a5a67592a39873827391738173a6536352763296a1847187418621a9409740)) = box27686_27_gram700_run32 := by decide +kernel

private def box27686_27_gram700_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram700_run32.bind (run row27686Orientation.signs 5 0x86919681862186b996b8))).map Grid.toRows)
private def box27686_27_gram700_run64 : Option (Grid 12) := box27686_27_gram700_run64Rows.map Grid.ofRows
private theorem box27686_27_gram700_run64_eq : (box27686_27_gram700_run32.bind (run row27686Orientation.signs 5 0x86919681862186b996b8)) = box27686_27_gram700_run64 := by decide +kernel

private theorem box27686_27_gram700_run : box27686_27_gram699_left.bind (run row27686Orientation.signs 69 0x86919681862186b996b898b696a561a5a6939562862186b996b88273817396a163718741862186b996b861a5a67592a39873827391738173a6536352763296a1847187418621a940974061a5a675957491749783a2738273527381732173a653635276328471874197314031327087a390a38493a98352738173a07391436352a3715371437170313270) = box27686_27_gram700_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x86919681862186b996b898b696a561a5a6939562862186b996b88273817396a163718741862186b996b861a5a67592a39873827391738173a6536352763296a1847187418621a940974061a5a675957491749783a2738273527381732173a653635276328471874197314031327087a390a38493a98352738173a07391436352a3715371437170313270 box27686_27_gram700_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x86919681862186b996b898b696a561a5a6939562862186b996b88273817396a163718741862186b996b861a5a67592a39873827391738173a6536352763296a1847187418621a9409740 box27686_27_gram700_run32_eq (box27686_27_gram700_run64_eq))

def box27686_27_gram700 : Tree 12 := .close 69 0x86919681862186b996b898b696a561a5a6939562862186b996b88273817396a163718741862186b996b861a5a67592a39873827391738173a6536352763296a1847187418621a940974061a5a675957491749783a2738273527381732173a653635276328471874197314031327087a390a38493a98352738173a07391436352a3715371437170313270
private theorem box27686_27_gram700_checked : box27686_27_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram699_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram700_run (by decide +kernel)

private def box27686_27_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram699_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296a196b8a67592a398738621a940974061a5957491749783a273827381732173a653635287414031327097a387a390a38493a98352738173a371637143717031))).map Grid.toRows)
private def box27686_27_gram701_run0 : Option (Grid 12) := box27686_27_gram701_run0Rows.map Grid.ofRows
private theorem box27686_27_gram701_run0_eq : (box27686_27_gram699_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296a196b8a67592a398738621a940974061a5957491749783a273827381732173a653635287414031327097a387a390a38493a98352738173a371637143717031)) = box27686_27_gram701_run0 := by decide +kernel

private def box27686_27_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram701_run0.bind (run row27686Orientation.signs 4 0x529696a5a6939562))).map Grid.toRows)
private def box27686_27_gram701_run32 : Option (Grid 12) := box27686_27_gram701_run32Rows.map Grid.ofRows
private theorem box27686_27_gram701_run32_eq : (box27686_27_gram701_run0.bind (run row27686Orientation.signs 4 0x529696a5a6939562)) = box27686_27_gram701_run32 := by decide +kernel

private theorem box27686_27_gram701_run : box27686_27_gram699_right.bind (run row27686Orientation.signs 36 0x529696a5a693956296a196b8a67592a398738621a940974061a5957491749783a273827381732173a653635287414031327097a387a390a38493a98352738173a371637143717031) = box27686_27_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x529696a5a693956296a196b8a67592a398738621a940974061a5957491749783a273827381732173a653635287414031327097a387a390a38493a98352738173a371637143717031 box27686_27_gram701_run0_eq (box27686_27_gram701_run32_eq)

def box27686_27_gram701 : Tree 12 := .close 36 0x529696a5a693956296a196b8a67592a398738621a940974061a5957491749783a273827381732173a653635287414031327097a387a390a38493a98352738173a371637143717031
private theorem box27686_27_gram701_checked : box27686_27_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram701_run (by decide +kernel)

def box27686_27_gram699 : Tree 12 := .split 34 0x5273705187413270a94084938173507370519840632087a384938073507398539543605285718471547153717051a341a04184a787a35273a073507387a175a1a471a371 3 7 (-8911222923936) box27686_27_gram700 box27686_27_gram701
private theorem box27686_27_gram699_checked : box27686_27_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram698_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram699_run box27686_27_gram699_left_eq box27686_27_gram699_right_eq box27686_27_gram700_checked box27686_27_gram701_checked

private def box27686_27_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram698_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram702_run0 : Option (Grid 12) := box27686_27_gram702_run0Rows.map Grid.ofRows
private theorem box27686_27_gram702_run0_eq : (box27686_27_gram698_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371)) = box27686_27_gram702_run0 := by decide +kernel

private theorem box27686_27_gram702_run : box27686_27_gram698_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371) = box27686_27_gram702_run0 :=
  box27686_27_gram702_run0_eq

private def box27686_27_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram702_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram702_left : Option (Grid 12) := box27686_27_gram702_leftRows.map Grid.ofRows
private theorem box27686_27_gram702_left_eq : splitChild? row27686Orientation.signs box27686_27_gram702_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram702_left := by decide +kernel

private def box27686_27_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram702_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram702_right : Option (Grid 12) := box27686_27_gram702_rightRows.map Grid.ofRows
private theorem box27686_27_gram702_right_eq : splitChild? row27686Orientation.signs box27686_27_gram702_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram702_right := by decide +kernel

private def box27686_27_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram702_left.bind (run row27686Orientation.signs 18 0xa9409840849360527632a051984052738073507363528471327087a375a3537143717031))).map Grid.toRows)
private def box27686_27_gram703_run0 : Option (Grid 12) := box27686_27_gram703_run0Rows.map Grid.ofRows
private theorem box27686_27_gram703_run0_eq : (box27686_27_gram702_left.bind (run row27686Orientation.signs 18 0xa9409840849360527632a051984052738073507363528471327087a375a3537143717031)) = box27686_27_gram703_run0 := by decide +kernel

private theorem box27686_27_gram703_run : box27686_27_gram702_left.bind (run row27686Orientation.signs 18 0xa9409840849360527632a051984052738073507363528471327087a375a3537143717031) = box27686_27_gram703_run0 :=
  box27686_27_gram703_run0_eq

private def box27686_27_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram703_run0 0 0 1 7 (-90355988240426) false).map Grid.toRows)
private def box27686_27_gram703_left : Option (Grid 12) := box27686_27_gram703_leftRows.map Grid.ofRows
private theorem box27686_27_gram703_left_eq : splitChild? row27686Orientation.signs box27686_27_gram703_run0 0 0 1 7 (-90355988240426) false = box27686_27_gram703_left := by decide +kernel

private def box27686_27_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram703_run0 0 0 1 7 (-90355988240426) true).map Grid.toRows)
private def box27686_27_gram703_right : Option (Grid 12) := box27686_27_gram703_rightRows.map Grid.ofRows
private theorem box27686_27_gram703_right_eq : splitChild? row27686Orientation.signs box27686_27_gram703_run0 0 0 1 7 (-90355988240426) true = box27686_27_gram703_right := by decide +kernel

private def box27686_27_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram703_left.bind (run row27686Orientation.signs 32 0x529696a5a693957395626352a6219621a940974061a596a392a3a273527321735371403196703270a9409740a67597a375a390a3a983a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram704_run0 : Option (Grid 12) := box27686_27_gram704_run0Rows.map Grid.ofRows
private theorem box27686_27_gram704_run0_eq : (box27686_27_gram703_left.bind (run row27686Orientation.signs 32 0x529696a5a693957395626352a6219621a940974061a596a392a3a273527321735371403196703270a9409740a67597a375a390a3a983a073a65376539143635275a1a471a3716371537143717031)) = box27686_27_gram704_run0 := by decide +kernel

private def box27686_27_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram704_run0.bind (run row27686Orientation.signs 7 0x529696a5a693957395626352a621))).map Grid.toRows)
private def box27686_27_gram704_run32 : Option (Grid 12) := box27686_27_gram704_run32Rows.map Grid.ofRows
private theorem box27686_27_gram704_run32_eq : (box27686_27_gram704_run0.bind (run row27686Orientation.signs 7 0x529696a5a693957395626352a621)) = box27686_27_gram704_run32 := by decide +kernel

private theorem box27686_27_gram704_run : box27686_27_gram703_left.bind (run row27686Orientation.signs 39 0x529696a5a693957395626352a6219621a940974061a596a392a3a273527321735371403196703270a9409740a67597a375a390a3a983a073a65376539143635275a1a471a3716371537143717031) = box27686_27_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x529696a5a693957395626352a6219621a940974061a596a392a3a273527321735371403196703270a9409740a67597a375a390a3a983a073a65376539143635275a1a471a3716371537143717031 box27686_27_gram704_run0_eq (box27686_27_gram704_run32_eq)

def box27686_27_gram704 : Tree 12 := .close 39 0x529696a5a693957395626352a6219621a940974061a596a392a3a273527321735371403196703270a9409740a67597a375a390a3a983a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_27_gram704_checked : box27686_27_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram704_run (by decide +kernel)

private def box27686_27_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram703_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6939573956296526352957153719621a940974061a596a375a392a39573a27352732173a65363529671537140313270a9409740914061a5a67597a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram705_run0 : Option (Grid 12) := box27686_27_gram705_run0Rows.map Grid.ofRows
private theorem box27686_27_gram705_run0_eq : (box27686_27_gram703_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6939573956296526352957153719621a940974061a596a375a392a39573a27352732173a65363529671537140313270a9409740914061a5a67597a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_27_gram705_run0 := by decide +kernel

private def box27686_27_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram705_run0.bind (run row27686Orientation.signs 17 0x529696a592a3a6939573956296526352957153719621a940974061a596a375a392a3))).map Grid.toRows)
private def box27686_27_gram705_run32 : Option (Grid 12) := box27686_27_gram705_run32Rows.map Grid.ofRows
private theorem box27686_27_gram705_run32_eq : (box27686_27_gram705_run0.bind (run row27686Orientation.signs 17 0x529696a592a3a6939573956296526352957153719621a940974061a596a375a392a3)) = box27686_27_gram705_run32 := by decide +kernel

private theorem box27686_27_gram705_run : box27686_27_gram703_right.bind (run row27686Orientation.signs 49 0x529696a592a3a6939573956296526352957153719621a940974061a596a375a392a39573a27352732173a65363529671537140313270a9409740914061a5a67597a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_27_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x529696a592a3a6939573956296526352957153719621a940974061a596a375a392a39573a27352732173a65363529671537140313270a9409740914061a5a67597a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_27_gram705_run0_eq (box27686_27_gram705_run32_eq)

def box27686_27_gram705 : Tree 12 := .close 49 0x529696a592a3a6939573956296526352957153719621a940974061a596a375a392a39573a27352732173a65363529671537140313270a9409740914061a5a67597a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_27_gram705_checked : box27686_27_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram705_run (by decide +kernel)

def box27686_27_gram703 : Tree 12 := .split 18 0xa9409840849360527632a051984052738073507363528471327087a375a3537143717031 1 7 (-90355988240426) box27686_27_gram704 box27686_27_gram705
private theorem box27686_27_gram703_checked : box27686_27_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram703_run box27686_27_gram703_left_eq box27686_27_gram703_right_eq box27686_27_gram704_checked box27686_27_gram705_checked

private def box27686_27_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram702_right.bind (run row27686Orientation.signs 14 0xa94098405273807384715371a0514031327087a375a3a37143717031))).map Grid.toRows)
private def box27686_27_gram706_run0 : Option (Grid 12) := box27686_27_gram706_run0Rows.map Grid.ofRows
private theorem box27686_27_gram706_run0_eq : (box27686_27_gram702_right.bind (run row27686Orientation.signs 14 0xa94098405273807384715371a0514031327087a375a3a37143717031)) = box27686_27_gram706_run0 := by decide +kernel

private theorem box27686_27_gram706_run : box27686_27_gram702_right.bind (run row27686Orientation.signs 14 0xa94098405273807384715371a0514031327087a375a3a37143717031) = box27686_27_gram706_run0 :=
  box27686_27_gram706_run0_eq

private def box27686_27_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram706_run0 0 0 1 7 (-90355988240426) false).map Grid.toRows)
private def box27686_27_gram706_left : Option (Grid 12) := box27686_27_gram706_leftRows.map Grid.ofRows
private theorem box27686_27_gram706_left_eq : splitChild? row27686Orientation.signs box27686_27_gram706_run0 0 0 1 7 (-90355988240426) false = box27686_27_gram706_left := by decide +kernel

private def box27686_27_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram706_run0 0 0 1 7 (-90355988240426) true).map Grid.toRows)
private def box27686_27_gram706_right : Option (Grid 12) := box27686_27_gram706_rightRows.map Grid.ofRows
private theorem box27686_27_gram706_right_eq : splitChild? row27686Orientation.signs box27686_27_gram706_run0 0 0 1 7 (-90355988240426) true = box27686_27_gram706_right := by decide +kernel

private def box27686_27_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram706_left.bind (run row27686Orientation.signs 32 0x816261528132826186b996b8529698739673827352738173217376926352763296719571862192a082703270a9409740914061a597a387a392a390a380a3a983a273827352732173a0738073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram707_run0 : Option (Grid 12) := box27686_27_gram707_run0Rows.map Grid.ofRows
private theorem box27686_27_gram707_run0_eq : (box27686_27_gram706_left.bind (run row27686Orientation.signs 32 0x816261528132826186b996b8529698739673827352738173217376926352763296719571862192a082703270a9409740914061a597a387a392a390a380a3a983a273827352732173a0738073a65376539143635275a1a471a3716371537143717031)) = box27686_27_gram707_run0 := by decide +kernel

private def box27686_27_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram707_run0.bind (run row27686Orientation.signs 17 0x816261528132826186b996b852969873967382735273817321737692635276329671))).map Grid.toRows)
private def box27686_27_gram707_run32 : Option (Grid 12) := box27686_27_gram707_run32Rows.map Grid.ofRows
private theorem box27686_27_gram707_run32_eq : (box27686_27_gram707_run0.bind (run row27686Orientation.signs 17 0x816261528132826186b996b852969873967382735273817321737692635276329671)) = box27686_27_gram707_run32 := by decide +kernel

private theorem box27686_27_gram707_run : box27686_27_gram706_left.bind (run row27686Orientation.signs 49 0x816261528132826186b996b8529698739673827352738173217376926352763296719571862192a082703270a9409740914061a597a387a392a390a380a3a983a273827352732173a0738073a65376539143635275a1a471a3716371537143717031) = box27686_27_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x816261528132826186b996b8529698739673827352738173217376926352763296719571862192a082703270a9409740914061a597a387a392a390a380a3a983a273827352732173a0738073a65376539143635275a1a471a3716371537143717031 box27686_27_gram707_run0_eq (box27686_27_gram707_run32_eq)

def box27686_27_gram707 : Tree 12 := .close 49 0x816261528132826186b996b8529698739673827352738173217376926352763296719571862192a082703270a9409740914061a597a387a392a390a380a3a983a273827352732173a0738073a65376539143635275a1a471a3716371537143717031
private theorem box27686_27_gram707_checked : box27686_27_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram707_run (by decide +kernel)

private def box27686_27_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram706_right.bind (run row27686Orientation.signs 32 0x529696a5a69395629652635296719571762192a0a9409740914061a592a3a27352732173a65363524031327097a375a390a3a9835273a07376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram708_run0 : Option (Grid 12) := box27686_27_gram708_run0Rows.map Grid.ofRows
private theorem box27686_27_gram708_run0_eq : (box27686_27_gram706_right.bind (run row27686Orientation.signs 32 0x529696a5a69395629652635296719571762192a0a9409740914061a592a3a27352732173a65363524031327097a375a390a3a9835273a07376539143635275a1a471a3716371537143717031)) = box27686_27_gram708_run0 := by decide +kernel

private def box27686_27_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram708_run0.bind (run row27686Orientation.signs 6 0x529696a5a693956296526352))).map Grid.toRows)
private def box27686_27_gram708_run32 : Option (Grid 12) := box27686_27_gram708_run32Rows.map Grid.ofRows
private theorem box27686_27_gram708_run32_eq : (box27686_27_gram708_run0.bind (run row27686Orientation.signs 6 0x529696a5a693956296526352)) = box27686_27_gram708_run32 := by decide +kernel

private theorem box27686_27_gram708_run : box27686_27_gram706_right.bind (run row27686Orientation.signs 38 0x529696a5a69395629652635296719571762192a0a9409740914061a592a3a27352732173a65363524031327097a375a390a3a9835273a07376539143635275a1a471a3716371537143717031) = box27686_27_gram708_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x529696a5a69395629652635296719571762192a0a9409740914061a592a3a27352732173a65363524031327097a375a390a3a9835273a07376539143635275a1a471a3716371537143717031 box27686_27_gram708_run0_eq (box27686_27_gram708_run32_eq)

def box27686_27_gram708 : Tree 12 := .close 38 0x529696a5a69395629652635296719571762192a0a9409740914061a592a3a27352732173a65363524031327097a375a390a3a9835273a07376539143635275a1a471a3716371537143717031
private theorem box27686_27_gram708_checked : box27686_27_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram708_run (by decide +kernel)

def box27686_27_gram706 : Tree 12 := .split 14 0xa94098405273807384715371a0514031327087a375a3a37143717031 1 7 (-90355988240426) box27686_27_gram707 box27686_27_gram708
private theorem box27686_27_gram706_checked : box27686_27_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram706_run box27686_27_gram706_left_eq box27686_27_gram706_right_eq box27686_27_gram707_checked box27686_27_gram708_checked

def box27686_27_gram702 : Tree 12 := .split 13 0x6320605284a787a3527350739853954387a175a154a1a471a371 3 7 (-8911222923936) box27686_27_gram703 box27686_27_gram706
private theorem box27686_27_gram702_checked : box27686_27_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram698_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram702_run box27686_27_gram702_left_eq box27686_27_gram702_right_eq box27686_27_gram703_checked box27686_27_gram706_checked

def box27686_27_gram698 : Tree 12 := .split 5 0x40313270537143717031 1 10 (129705310144092) box27686_27_gram699 box27686_27_gram702
theorem box27686_27_gram698_checked : box27686_27_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram697_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram698_run box27686_27_gram698_left_eq box27686_27_gram698_right_eq box27686_27_gram699_checked box27686_27_gram702_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
