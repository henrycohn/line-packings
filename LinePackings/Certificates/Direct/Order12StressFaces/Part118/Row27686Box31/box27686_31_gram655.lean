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
private def box27686_31_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram637_right.bind (run row27686Orientation.signs 5 0x98314031914343717341))).map Grid.toRows)
private def box27686_31_gram655_run0 : Option (Grid 12) := box27686_31_gram655_run0Rows.map Grid.ofRows
private theorem box27686_31_gram655_run0_eq : (box27686_31_gram637_right.bind (run row27686Orientation.signs 5 0x98314031914343717341)) = box27686_31_gram655_run0 := by decide +kernel

private theorem box27686_31_gram655_run : box27686_31_gram637_right.bind (run row27686Orientation.signs 5 0x98314031914343717341) = box27686_31_gram655_run0 :=
  box27686_31_gram655_run0_eq

private def box27686_31_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram655_run0 0 0 3 7 (-35596339593504) false).map Grid.toRows)
private def box27686_31_gram655_left : Option (Grid 12) := box27686_31_gram655_leftRows.map Grid.ofRows
private theorem box27686_31_gram655_left_eq : splitChild? row27686Orientation.signs box27686_31_gram655_run0 0 0 3 7 (-35596339593504) false = box27686_31_gram655_left := by decide +kernel

private def box27686_31_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram655_run0 0 0 3 7 (-35596339593504) true).map Grid.toRows)
private def box27686_31_gram655_right : Option (Grid 12) := box27686_31_gram655_rightRows.map Grid.ofRows
private theorem box27686_31_gram655_right_eq : splitChild? row27686Orientation.signs box27686_31_gram655_run0 0 0 3 7 (-35596339593504) true = box27686_31_gram655_right := by decide +kernel

private def box27686_31_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram655_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_31_gram656_run0 : Option (Grid 12) := box27686_31_gram656_run0Rows.map Grid.ofRows
private theorem box27686_31_gram656_run0_eq : (box27686_31_gram655_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_31_gram656_run0 := by decide +kernel

private theorem box27686_31_gram656_run : box27686_31_gram655_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_31_gram656_run0 :=
  box27686_31_gram656_run0_eq

def box27686_31_gram656 : Tree 12 := .close 2 0x31744371
private theorem box27686_31_gram656_checked : box27686_31_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram655_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram656_run (by decide +kernel)

private def box27686_31_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram655_right.bind (run row27686Orientation.signs 6 0x8471327087a38493a3717031))).map Grid.toRows)
private def box27686_31_gram657_run0 : Option (Grid 12) := box27686_31_gram657_run0Rows.map Grid.ofRows
private theorem box27686_31_gram657_run0_eq : (box27686_31_gram655_right.bind (run row27686Orientation.signs 6 0x8471327087a38493a3717031)) = box27686_31_gram657_run0 := by decide +kernel

private theorem box27686_31_gram657_run : box27686_31_gram655_right.bind (run row27686Orientation.signs 6 0x8471327087a38493a3717031) = box27686_31_gram657_run0 :=
  box27686_31_gram657_run0_eq

private def box27686_31_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram657_run0 0 0 1 10 (129777259054873) false).map Grid.toRows)
private def box27686_31_gram657_left : Option (Grid 12) := box27686_31_gram657_leftRows.map Grid.ofRows
private theorem box27686_31_gram657_left_eq : splitChild? row27686Orientation.signs box27686_31_gram657_run0 0 0 1 10 (129777259054873) false = box27686_31_gram657_left := by decide +kernel

private def box27686_31_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram657_run0 0 0 1 10 (129777259054873) true).map Grid.toRows)
private def box27686_31_gram657_right : Option (Grid 12) := box27686_31_gram657_rightRows.map Grid.ofRows
private theorem box27686_31_gram657_right_eq : splitChild? row27686Orientation.signs box27686_31_gram657_run0 0 0 1 10 (129777259054873) true = box27686_31_gram657_right := by decide +kernel

private def box27686_31_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram657_left.bind (run row27686Orientation.signs 2 0x98408073))).map Grid.toRows)
private def box27686_31_gram658_run0 : Option (Grid 12) := box27686_31_gram658_run0Rows.map Grid.ofRows
private theorem box27686_31_gram658_run0_eq : (box27686_31_gram657_left.bind (run row27686Orientation.signs 2 0x98408073)) = box27686_31_gram658_run0 := by decide +kernel

private theorem box27686_31_gram658_run : box27686_31_gram657_left.bind (run row27686Orientation.signs 2 0x98408073) = box27686_31_gram658_run0 :=
  box27686_31_gram658_run0_eq

private def box27686_31_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram658_run0 0 0 1 7 (-93331737768461) false).map Grid.toRows)
private def box27686_31_gram658_left : Option (Grid 12) := box27686_31_gram658_leftRows.map Grid.ofRows
private theorem box27686_31_gram658_left_eq : splitChild? row27686Orientation.signs box27686_31_gram658_run0 0 0 1 7 (-93331737768461) false = box27686_31_gram658_left := by decide +kernel

private def box27686_31_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram658_run0 0 0 1 7 (-93331737768461) true).map Grid.toRows)
private def box27686_31_gram658_right : Option (Grid 12) := box27686_31_gram658_rightRows.map Grid.ofRows
private theorem box27686_31_gram658_right_eq : splitChild? row27686Orientation.signs box27686_31_gram658_run0 0 0 1 7 (-93331737768461) true = box27686_31_gram658_right := by decide +kernel

private def box27686_31_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram658_left.bind (run row27686Orientation.signs 25 0x63526320605250419740914087a392735273987154715371a341a0414031327097409143904375a1a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram659_run0 : Option (Grid 12) := box27686_31_gram659_run0Rows.map Grid.ofRows
private theorem box27686_31_gram659_run0_eq : (box27686_31_gram658_left.bind (run row27686Orientation.signs 25 0x63526320605250419740914087a392735273987154715371a341a0414031327097409143904375a1a471a371437197417031)) = box27686_31_gram659_run0 := by decide +kernel

private theorem box27686_31_gram659_run : box27686_31_gram658_left.bind (run row27686Orientation.signs 25 0x63526320605250419740914087a392735273987154715371a341a0414031327097409143904375a1a471a371437197417031) = box27686_31_gram659_run0 :=
  box27686_31_gram659_run0_eq

private def box27686_31_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram659_run0 0 0 3 7 (-30112636682788) false).map Grid.toRows)
private def box27686_31_gram659_left : Option (Grid 12) := box27686_31_gram659_leftRows.map Grid.ofRows
private theorem box27686_31_gram659_left_eq : splitChild? row27686Orientation.signs box27686_31_gram659_run0 0 0 3 7 (-30112636682788) false = box27686_31_gram659_left := by decide +kernel

private def box27686_31_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram659_run0 0 0 3 7 (-30112636682788) true).map Grid.toRows)
private def box27686_31_gram659_right : Option (Grid 12) := box27686_31_gram659_rightRows.map Grid.ofRows
private theorem box27686_31_gram659_right_eq : splitChild? row27686Orientation.signs box27686_31_gram659_run0 0 0 3 7 (-30112636682788) true = box27686_31_gram659_right := by decide +kernel

private def box27686_31_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram659_left.bind (run row27686Orientation.signs 32 0x7320329792659753965295b6529692a39673b57395737692635276329571973163219670a94097409140b398b79492a390a3b7839873a273527321737653635260527632503140313270a9409740b39887a38793a98398735273a073a37153714371973170313270))).map Grid.toRows)
private def box27686_31_gram660_run0 : Option (Grid 12) := box27686_31_gram660_run0Rows.map Grid.ofRows
private theorem box27686_31_gram660_run0_eq : (box27686_31_gram659_left.bind (run row27686Orientation.signs 32 0x7320329792659753965295b6529692a39673b57395737692635276329571973163219670a94097409140b398b79492a390a3b7839873a273527321737653635260527632503140313270a9409740b39887a38793a98398735273a073a37153714371973170313270)) = box27686_31_gram660_run0 := by decide +kernel

private def box27686_31_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram660_run0.bind (run row27686Orientation.signs 20 0x7320329792659753965295b6529692a39673b57395737692635276329571973163219670a9409740))).map Grid.toRows)
private def box27686_31_gram660_run32 : Option (Grid 12) := box27686_31_gram660_run32Rows.map Grid.ofRows
private theorem box27686_31_gram660_run32_eq : (box27686_31_gram660_run0.bind (run row27686Orientation.signs 20 0x7320329792659753965295b6529692a39673b57395737692635276329571973163219670a9409740)) = box27686_31_gram660_run32 := by decide +kernel

private theorem box27686_31_gram660_run : box27686_31_gram659_left.bind (run row27686Orientation.signs 52 0x7320329792659753965295b6529692a39673b57395737692635276329571973163219670a94097409140b398b79492a390a3b7839873a273527321737653635260527632503140313270a9409740b39887a38793a98398735273a073a37153714371973170313270) = box27686_31_gram660_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x7320329792659753965295b6529692a39673b57395737692635276329571973163219670a94097409140b398b79492a390a3b7839873a273527321737653635260527632503140313270a9409740b39887a38793a98398735273a073a37153714371973170313270 box27686_31_gram660_run0_eq (box27686_31_gram660_run32_eq)

def box27686_31_gram660 : Tree 12 := .close 52 0x7320329792659753965295b6529692a39673b57395737692635276329571973163219670a94097409140b398b79492a390a3b7839873a273527321737653635260527632503140313270a9409740b39887a38793a98398735273a073a37153714371973170313270
private theorem box27686_31_gram660_checked : box27686_31_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram659_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram660_run (by decide +kernel)

private def box27686_31_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram659_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6859673857376926352763285718621632186b961a596a392a39873a2738273527381732173a653635296a163713270a940974061a5a67587a38793a98398735273a073a65363527632a37170313270))).map Grid.toRows)
private def box27686_31_gram661_run0 : Option (Grid 12) := box27686_31_gram661_run0Rows.map Grid.ofRows
private theorem box27686_31_gram661_run0_eq : (box27686_31_gram659_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6859673857376926352763285718621632186b961a596a392a39873a2738273527381732173a653635296a163713270a940974061a5a67587a38793a98398735273a073a65363527632a37170313270)) = box27686_31_gram661_run0 := by decide +kernel

private def box27686_31_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram661_run0.bind (run row27686Orientation.signs 11 0x63a996b898b6a6859673857376926352763285718621))).map Grid.toRows)
private def box27686_31_gram661_run32 : Option (Grid 12) := box27686_31_gram661_run32Rows.map Grid.ofRows
private theorem box27686_31_gram661_run32_eq : (box27686_31_gram661_run0.bind (run row27686Orientation.signs 11 0x63a996b898b6a6859673857376926352763285718621)) = box27686_31_gram661_run32 := by decide +kernel

private theorem box27686_31_gram661_run : box27686_31_gram659_right.bind (run row27686Orientation.signs 43 0x63a996b898b6a6859673857376926352763285718621632186b961a596a392a39873a2738273527381732173a653635296a163713270a940974061a5a67587a38793a98398735273a073a65363527632a37170313270) = box27686_31_gram661_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63a996b898b6a6859673857376926352763285718621632186b961a596a392a39873a2738273527381732173a653635296a163713270a940974061a5a67587a38793a98398735273a073a65363527632a37170313270 box27686_31_gram661_run0_eq (box27686_31_gram661_run32_eq)

def box27686_31_gram661 : Tree 12 := .close 43 0x63a996b898b6a6859673857376926352763285718621632186b961a596a392a39873a2738273527381732173a653635296a163713270a940974061a5a67587a38793a98398735273a073a65363527632a37170313270
private theorem box27686_31_gram661_checked : box27686_31_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram659_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram661_run (by decide +kernel)

def box27686_31_gram659 : Tree 12 := .split 25 0x63526320605250419740914087a392735273987154715371a341a0414031327097409143904375a1a471a371437197417031 3 7 (-30112636682788) box27686_31_gram660 box27686_31_gram661
private theorem box27686_31_gram659_checked : box27686_31_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram658_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram659_run box27686_31_gram659_left_eq box27686_31_gram659_right_eq box27686_31_gram660_checked box27686_31_gram661_checked

private def box27686_31_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram658_right.bind (run row27686Orientation.signs 30 0x95719731a940984097409140632080a352739043605280918471a041973150314031327087a38493a9835273a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram662_run0 : Option (Grid 12) := box27686_31_gram662_run0Rows.map Grid.ofRows
private theorem box27686_31_gram662_run0_eq : (box27686_31_gram658_right.bind (run row27686Orientation.signs 30 0x95719731a940984097409140632080a352739043605280918471a041973150314031327087a38493a9835273a073914375a1a471a371537143717031)) = box27686_31_gram662_run0 := by decide +kernel

private theorem box27686_31_gram662_run : box27686_31_gram658_right.bind (run row27686Orientation.signs 30 0x95719731a940984097409140632080a352739043605280918471a041973150314031327087a38493a9835273a073914375a1a471a371537143717031) = box27686_31_gram662_run0 :=
  box27686_31_gram662_run0_eq

private def box27686_31_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram662_run0 0 0 3 7 (-30112636682788) false).map Grid.toRows)
private def box27686_31_gram662_left : Option (Grid 12) := box27686_31_gram662_leftRows.map Grid.ofRows
private theorem box27686_31_gram662_left_eq : splitChild? row27686Orientation.signs box27686_31_gram662_run0 0 0 3 7 (-30112636682788) false = box27686_31_gram662_left := by decide +kernel

private def box27686_31_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram662_run0 0 0 3 7 (-30112636682788) true).map Grid.toRows)
private def box27686_31_gram662_right : Option (Grid 12) := box27686_31_gram662_rightRows.map Grid.ofRows
private theorem box27686_31_gram662_right_eq : splitChild? row27686Orientation.signs box27686_31_gram662_run0 0 0 3 7 (-30112636682788) true = box27686_31_gram662_right := by decide +kernel

private def box27686_31_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram662_left.bind (run row27686Orientation.signs 32 0x769376536352763263a996b898b6529692a396739273a6537653635276328621321086b9529661a596738273527381732173a6537653635276323210529698739673957392732173765363527632637197319650a940974091409610321061a592a3879398739573a27392735273917321735073a65390436352605276325371a041503140313270974087a375a352736352a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram663_run0 : Option (Grid 12) := box27686_31_gram663_run0Rows.map Grid.ofRows
private theorem box27686_31_gram663_run0_eq : (box27686_31_gram662_left.bind (run row27686Orientation.signs 32 0x769376536352763263a996b898b6529692a396739273a6537653635276328621321086b9529661a596738273527381732173a6537653635276323210529698739673957392732173765363527632637197319650a940974091409610321061a592a3879398739573a27392735273917321735073a65390436352605276325371a041503140313270974087a375a352736352a3715371437170313270)) = box27686_31_gram663_run0 := by decide +kernel

private def box27686_31_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram663_run0.bind (run row27686Orientation.signs 32 0x769376536352763263a996b898b6529692a396739273a6537653635276328621321086b9529661a596738273527381732173a6537653635276323210529698739673957392732173765363527632637197319650a940974091409610))).map Grid.toRows)
private def box27686_31_gram663_run32 : Option (Grid 12) := box27686_31_gram663_run32Rows.map Grid.ofRows
private theorem box27686_31_gram663_run32_eq : (box27686_31_gram663_run0.bind (run row27686Orientation.signs 32 0x769376536352763263a996b898b6529692a396739273a6537653635276328621321086b9529661a596738273527381732173a6537653635276323210529698739673957392732173765363527632637197319650a940974091409610)) = box27686_31_gram663_run32 := by decide +kernel

private def box27686_31_gram663_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram663_run32.bind (run row27686Orientation.signs 14 0x769376536352763263a996b898b6529692a396739273a65376536352))).map Grid.toRows)
private def box27686_31_gram663_run64 : Option (Grid 12) := box27686_31_gram663_run64Rows.map Grid.ofRows
private theorem box27686_31_gram663_run64_eq : (box27686_31_gram663_run32.bind (run row27686Orientation.signs 14 0x769376536352763263a996b898b6529692a396739273a65376536352)) = box27686_31_gram663_run64 := by decide +kernel

private theorem box27686_31_gram663_run : box27686_31_gram662_left.bind (run row27686Orientation.signs 78 0x769376536352763263a996b898b6529692a396739273a6537653635276328621321086b9529661a596738273527381732173a6537653635276323210529698739673957392732173765363527632637197319650a940974091409610321061a592a3879398739573a27392735273917321735073a65390436352605276325371a041503140313270974087a375a352736352a3715371437170313270) = box27686_31_gram663_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x769376536352763263a996b898b6529692a396739273a6537653635276328621321086b9529661a596738273527381732173a6537653635276323210529698739673957392732173765363527632637197319650a940974091409610321061a592a3879398739573a27392735273917321735073a65390436352605276325371a041503140313270974087a375a352736352a3715371437170313270 box27686_31_gram663_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x769376536352763263a996b898b6529692a396739273a6537653635276328621321086b9529661a596738273527381732173a6537653635276323210529698739673957392732173765363527632637197319650a940974091409610 box27686_31_gram663_run32_eq (box27686_31_gram663_run64_eq))

def box27686_31_gram663 : Tree 12 := .close 78 0x769376536352763263a996b898b6529692a396739273a6537653635276328621321086b9529661a596738273527381732173a6537653635276323210529698739673957392732173765363527632637197319650a940974091409610321061a592a3879398739573a27392735273917321735073a65390436352605276325371a041503140313270974087a375a352736352a3715371437170313270
private theorem box27686_31_gram663_checked : box27686_31_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram662_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram663_run (by decide +kernel)

private def box27686_31_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram662_right.bind (run row27686Orientation.signs 32 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a65363527632862186b996b8529661a59673a653765363527632862186b9529661a59673a65376536352763252969673765363525296967376537632637196a3827381736352763296a1637161a5a67592a3879398739573a27352732173a65363527632537197313270a9409740914087a375a390a3a983987392735273a0736352a37170313270))).map Grid.toRows)
private def box27686_31_gram664_run0 : Option (Grid 12) := box27686_31_gram664_run0Rows.map Grid.ofRows
private theorem box27686_31_gram664_run0_eq : (box27686_31_gram662_right.bind (run row27686Orientation.signs 32 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a65363527632862186b996b8529661a59673a653765363527632862186b9529661a59673a65376536352763252969673765363525296967376537632637196a3827381736352763296a1637161a5a67592a3879398739573a27352732173a65363527632537197313270a9409740914087a375a390a3a983987392735273a0736352a37170313270)) = box27686_31_gram664_run0 := by decide +kernel

private def box27686_31_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram664_run0.bind (run row27686Orientation.signs 32 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a65363527632862186b996b8529661a59673a653765363527632862186b9529661a59673a65376536352763252969673765363525296967376537632637196a38273817363527632))).map Grid.toRows)
private def box27686_31_gram664_run32 : Option (Grid 12) := box27686_31_gram664_run32Rows.map Grid.ofRows
private theorem box27686_31_gram664_run32_eq : (box27686_31_gram664_run0.bind (run row27686Orientation.signs 32 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a65363527632862186b996b8529661a59673a653765363527632862186b9529661a59673a65376536352763252969673765363525296967376537632637196a38273817363527632)) = box27686_31_gram664_run32 := by decide +kernel

private def box27686_31_gram664_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram664_run32.bind (run row27686Orientation.signs 32 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a653635276328621))).map Grid.toRows)
private def box27686_31_gram664_run64 : Option (Grid 12) := box27686_31_gram664_run64Rows.map Grid.ofRows
private theorem box27686_31_gram664_run64_eq : (box27686_31_gram664_run32.bind (run row27686Orientation.signs 32 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a653635276328621)) = box27686_31_gram664_run64 := by decide +kernel

private def box27686_31_gram664_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram664_run64.bind (run row27686Orientation.signs 3 0x769396839753))).map Grid.toRows)
private def box27686_31_gram664_run96 : Option (Grid 12) := box27686_31_gram664_run96Rows.map Grid.ofRows
private theorem box27686_31_gram664_run96_eq : (box27686_31_gram664_run64.bind (run row27686Orientation.signs 3 0x769396839753)) = box27686_31_gram664_run96 := by decide +kernel

private theorem box27686_31_gram664_run : box27686_31_gram662_right.bind (run row27686Orientation.signs 99 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a65363527632862186b996b8529661a59673a653765363527632862186b9529661a59673a65376536352763252969673765363525296967376537632637196a3827381736352763296a1637161a5a67592a3879398739573a27352732173a65363527632537197313270a9409740914087a375a390a3a983987392735273a0736352a37170313270) = box27686_31_gram664_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a65363527632862186b996b8529661a59673a653765363527632862186b9529661a59673a65376536352763252969673765363525296967376537632637196a3827381736352763296a1637161a5a67592a3879398739573a27352732173a65363527632537197313270a9409740914087a375a390a3a983987392735273a0736352a37170313270 box27686_31_gram664_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a65363527632862186b996b8529661a59673a653765363527632862186b9529661a59673a65376536352763252969673765363525296967376537632637196a38273817363527632 box27686_31_gram664_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a653635276328621 box27686_31_gram664_run64_eq (box27686_31_gram664_run96_eq)))

def box27686_31_gram664 : Tree 12 := .close 99 0x7693968397539562769163a996b898b6529661a5a693967376536352862186b996b8529661a59673a65376536352862186b996b863a8529661a5a6759673a65363527632862186b996b8529661a59673a653765363527632862186b9529661a59673a65376536352763252969673765363525296967376537632637196a3827381736352763296a1637161a5a67592a3879398739573a27352732173a65363527632537197313270a9409740914087a375a390a3a983987392735273a0736352a37170313270
private theorem box27686_31_gram664_checked : box27686_31_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram662_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram664_run (by decide +kernel)

def box27686_31_gram662 : Tree 12 := .split 30 0x95719731a940984097409140632080a352739043605280918471a041973150314031327087a38493a9835273a073914375a1a471a371537143717031 3 7 (-30112636682788) box27686_31_gram663 box27686_31_gram664
private theorem box27686_31_gram662_checked : box27686_31_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram662_run box27686_31_gram662_left_eq box27686_31_gram662_right_eq box27686_31_gram663_checked box27686_31_gram664_checked

def box27686_31_gram658 : Tree 12 := .split 2 0x98408073 1 7 (-93331737768461) box27686_31_gram659 box27686_31_gram662
private theorem box27686_31_gram658_checked : box27686_31_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram657_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram658_run box27686_31_gram658_left_eq box27686_31_gram658_right_eq box27686_31_gram659_checked box27686_31_gram662_checked

private def box27686_31_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram657_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_31_gram665_run0 : Option (Grid 12) := box27686_31_gram665_run0Rows.map Grid.ofRows
private theorem box27686_31_gram665_run0_eq : (box27686_31_gram657_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_31_gram665_run0 := by decide +kernel

private theorem box27686_31_gram665_run : box27686_31_gram657_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_31_gram665_run0 :=
  box27686_31_gram665_run0_eq

private def box27686_31_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram665_run0 0 0 1 7 (-93331737768461) false).map Grid.toRows)
private def box27686_31_gram665_left : Option (Grid 12) := box27686_31_gram665_leftRows.map Grid.ofRows
private theorem box27686_31_gram665_left_eq : splitChild? row27686Orientation.signs box27686_31_gram665_run0 0 0 1 7 (-93331737768461) false = box27686_31_gram665_left := by decide +kernel

private def box27686_31_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram665_run0 0 0 1 7 (-93331737768461) true).map Grid.toRows)
private def box27686_31_gram665_right : Option (Grid 12) := box27686_31_gram665_rightRows.map Grid.ofRows
private theorem box27686_31_gram665_right_eq : splitChild? row27686Orientation.signs box27686_31_gram665_run0 0 0 1 7 (-93331737768461) true = box27686_31_gram665_right := by decide +kernel

private def box27686_31_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram665_left.bind (run row27686Orientation.signs 24 0xa94097409140632090436052973150314031984087a380a38493a9835273a073807375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_31_gram666_run0 : Option (Grid 12) := box27686_31_gram666_run0Rows.map Grid.ofRows
private theorem box27686_31_gram666_run0_eq : (box27686_31_gram665_left.bind (run row27686Orientation.signs 24 0xa94097409140632090436052973150314031984087a380a38493a9835273a073807375a1a4718471a371537143717031)) = box27686_31_gram666_run0 := by decide +kernel

private theorem box27686_31_gram666_run : box27686_31_gram665_left.bind (run row27686Orientation.signs 24 0xa94097409140632090436052973150314031984087a380a38493a9835273a073807375a1a4718471a371537143717031) = box27686_31_gram666_run0 :=
  box27686_31_gram666_run0_eq

private def box27686_31_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram666_run0 0 0 3 7 (-30112636682788) false).map Grid.toRows)
private def box27686_31_gram666_left : Option (Grid 12) := box27686_31_gram666_leftRows.map Grid.ofRows
private theorem box27686_31_gram666_left_eq : splitChild? row27686Orientation.signs box27686_31_gram666_run0 0 0 3 7 (-30112636682788) false = box27686_31_gram666_left := by decide +kernel

private def box27686_31_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram666_run0 0 0 3 7 (-30112636682788) true).map Grid.toRows)
private def box27686_31_gram666_right : Option (Grid 12) := box27686_31_gram666_rightRows.map Grid.ofRows
private theorem box27686_31_gram666_right_eq : splitChild? row27686Orientation.signs box27686_31_gram666_run0 0 0 3 7 (-30112636682788) true = box27686_31_gram666_right := by decide +kernel

private def box27686_31_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram666_left.bind (run row27686Orientation.signs 32 0x926592739753965295b652969673b573957363527632962163219610b39861a5b7839873527391732173a65376536352605232709740b398b79487a375a392a387939873a27392735273a3715371973170313270))).map Grid.toRows)
private def box27686_31_gram667_run0 : Option (Grid 12) := box27686_31_gram667_run0Rows.map Grid.ofRows
private theorem box27686_31_gram667_run0_eq : (box27686_31_gram666_left.bind (run row27686Orientation.signs 32 0x926592739753965295b652969673b573957363527632962163219610b39861a5b7839873527391732173a65376536352605232709740b398b79487a375a392a387939873a27392735273a3715371973170313270)) = box27686_31_gram667_run0 := by decide +kernel

private def box27686_31_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram667_run0.bind (run row27686Orientation.signs 10 0x926592739753965295b652969673b57395736352))).map Grid.toRows)
private def box27686_31_gram667_run32 : Option (Grid 12) := box27686_31_gram667_run32Rows.map Grid.ofRows
private theorem box27686_31_gram667_run32_eq : (box27686_31_gram667_run0.bind (run row27686Orientation.signs 10 0x926592739753965295b652969673b57395736352)) = box27686_31_gram667_run32 := by decide +kernel

private theorem box27686_31_gram667_run : box27686_31_gram666_left.bind (run row27686Orientation.signs 42 0x926592739753965295b652969673b573957363527632962163219610b39861a5b7839873527391732173a65376536352605232709740b398b79487a375a392a387939873a27392735273a3715371973170313270) = box27686_31_gram667_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x926592739753965295b652969673b573957363527632962163219610b39861a5b7839873527391732173a65376536352605232709740b398b79487a375a392a387939873a27392735273a3715371973170313270 box27686_31_gram667_run0_eq (box27686_31_gram667_run32_eq)

def box27686_31_gram667 : Tree 12 := .close 42 0x926592739753965295b652969673b573957363527632962163219610b39861a5b7839873527391732173a65376536352605232709740b398b79487a375a392a387939873a27392735273a3715371973170313270
private theorem box27686_31_gram667_checked : box27686_31_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram666_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram667_run (by decide +kernel)

private def box27686_31_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram666_right.bind (run row27686Orientation.signs 32 0x7693967397537653635263a996b895b65296a6959273a9539753965286b995b65296a6759673b57376537632637196218621961061a5b79492a3b783957382738173a6536072635260527632b3988793987392735273917321737653635297313270a940974087a392a3a27392735273a073a37170313270))).map Grid.toRows)
private def box27686_31_gram668_run0 : Option (Grid 12) := box27686_31_gram668_run0Rows.map Grid.ofRows
private theorem box27686_31_gram668_run0_eq : (box27686_31_gram666_right.bind (run row27686Orientation.signs 32 0x7693967397537653635263a996b895b65296a6959273a9539753965286b995b65296a6759673b57376537632637196218621961061a5b79492a3b783957382738173a6536072635260527632b3988793987392735273917321737653635297313270a940974087a392a3a27392735273a073a37170313270)) = box27686_31_gram668_run0 := by decide +kernel

private def box27686_31_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram668_run0.bind (run row27686Orientation.signs 28 0x7693967397537653635263a996b895b65296a6959273a9539753965286b995b65296a6759673b57376537632637196218621961061a5b794))).map Grid.toRows)
private def box27686_31_gram668_run32 : Option (Grid 12) := box27686_31_gram668_run32Rows.map Grid.ofRows
private theorem box27686_31_gram668_run32_eq : (box27686_31_gram668_run0.bind (run row27686Orientation.signs 28 0x7693967397537653635263a996b895b65296a6959273a9539753965286b995b65296a6759673b57376537632637196218621961061a5b794)) = box27686_31_gram668_run32 := by decide +kernel

private theorem box27686_31_gram668_run : box27686_31_gram666_right.bind (run row27686Orientation.signs 60 0x7693967397537653635263a996b895b65296a6959273a9539753965286b995b65296a6759673b57376537632637196218621961061a5b79492a3b783957382738173a6536072635260527632b3988793987392735273917321737653635297313270a940974087a392a3a27392735273a073a37170313270) = box27686_31_gram668_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x7693967397537653635263a996b895b65296a6959273a9539753965286b995b65296a6759673b57376537632637196218621961061a5b79492a3b783957382738173a6536072635260527632b3988793987392735273917321737653635297313270a940974087a392a3a27392735273a073a37170313270 box27686_31_gram668_run0_eq (box27686_31_gram668_run32_eq)

def box27686_31_gram668 : Tree 12 := .close 60 0x7693967397537653635263a996b895b65296a6959273a9539753965286b995b65296a6759673b57376537632637196218621961061a5b79492a3b783957382738173a6536072635260527632b3988793987392735273917321737653635297313270a940974087a392a3a27392735273a073a37170313270
private theorem box27686_31_gram668_checked : box27686_31_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram666_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram668_run (by decide +kernel)

def box27686_31_gram666 : Tree 12 := .split 24 0xa94097409140632090436052973150314031984087a380a38493a9835273a073807375a1a4718471a371537143717031 3 7 (-30112636682788) box27686_31_gram667 box27686_31_gram668
private theorem box27686_31_gram666_checked : box27686_31_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram665_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram666_run box27686_31_gram666_left_eq box27686_31_gram666_right_eq box27686_31_gram667_checked box27686_31_gram668_checked

private def box27686_31_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram665_right.bind (run row27686Orientation.signs 32 0xa940961061a5a67590a3a653635260527632527363529571504132a0a9409740632090a39283a2735273605254719741a041503140313270a940984064a5a67587a380a38493a98382735273a0738073914387a175a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram669_run0 : Option (Grid 12) := box27686_31_gram669_run0Rows.map Grid.ofRows
private theorem box27686_31_gram669_run0_eq : (box27686_31_gram665_right.bind (run row27686Orientation.signs 32 0xa940961061a5a67590a3a653635260527632527363529571504132a0a9409740632090a39283a2735273605254719741a041503140313270a940984064a5a67587a380a38493a98382735273a0738073914387a175a1a4718471a3716371537143717031)) = box27686_31_gram669_run0 := by decide +kernel

private def box27686_31_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram669_run0.bind (run row27686Orientation.signs 18 0xa940961061a5a67590a3a653635260527632527363529571504132a0a9409740632090a3))).map Grid.toRows)
private def box27686_31_gram669_run32 : Option (Grid 12) := box27686_31_gram669_run32Rows.map Grid.ofRows
private theorem box27686_31_gram669_run32_eq : (box27686_31_gram669_run0.bind (run row27686Orientation.signs 18 0xa940961061a5a67590a3a653635260527632527363529571504132a0a9409740632090a3)) = box27686_31_gram669_run32 := by decide +kernel

private theorem box27686_31_gram669_run : box27686_31_gram665_right.bind (run row27686Orientation.signs 50 0xa940961061a5a67590a3a653635260527632527363529571504132a0a9409740632090a39283a2735273605254719741a041503140313270a940984064a5a67587a380a38493a98382735273a0738073914387a175a1a4718471a3716371537143717031) = box27686_31_gram669_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa940961061a5a67590a3a653635260527632527363529571504132a0a9409740632090a39283a2735273605254719741a041503140313270a940984064a5a67587a380a38493a98382735273a0738073914387a175a1a4718471a3716371537143717031 box27686_31_gram669_run0_eq (box27686_31_gram669_run32_eq)

private def box27686_31_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram669_run32 0 0 3 7 (-30112636682788) false).map Grid.toRows)
private def box27686_31_gram669_left : Option (Grid 12) := box27686_31_gram669_leftRows.map Grid.ofRows
private theorem box27686_31_gram669_left_eq : splitChild? row27686Orientation.signs box27686_31_gram669_run32 0 0 3 7 (-30112636682788) false = box27686_31_gram669_left := by decide +kernel

private def box27686_31_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram669_run32 0 0 3 7 (-30112636682788) true).map Grid.toRows)
private def box27686_31_gram669_right : Option (Grid 12) := box27686_31_gram669_rightRows.map Grid.ofRows
private theorem box27686_31_gram669_right_eq : splitChild? row27686Orientation.signs box27686_31_gram669_run32 0 0 3 7 (-30112636682788) true = box27686_31_gram669_right := by decide +kernel

private def box27686_31_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram669_left.bind (run row27686Orientation.signs 31 0x926592a3a95395629652529692a396739573a27352736352763263715371973132a0a9409740914096a375a3a2735273a073a65376536352a37170313270))).map Grid.toRows)
private def box27686_31_gram670_run0 : Option (Grid 12) := box27686_31_gram670_run0Rows.map Grid.ofRows
private theorem box27686_31_gram670_run0_eq : (box27686_31_gram669_left.bind (run row27686Orientation.signs 31 0x926592a3a95395629652529692a396739573a27352736352763263715371973132a0a9409740914096a375a3a2735273a073a65376536352a37170313270)) = box27686_31_gram670_run0 := by decide +kernel

private theorem box27686_31_gram670_run : box27686_31_gram669_left.bind (run row27686Orientation.signs 31 0x926592a3a95395629652529692a396739573a27352736352763263715371973132a0a9409740914096a375a3a2735273a073a65376536352a37170313270) = box27686_31_gram670_run0 :=
  box27686_31_gram670_run0_eq

def box27686_31_gram670 : Tree 12 := .close 31 0x926592a3a95395629652529692a396739573a27352736352763263715371973132a0a9409740914096a375a3a2735273a073a65376536352a37170313270
private theorem box27686_31_gram670_checked : box27686_31_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram669_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram670_run (by decide +kernel)

private def box27686_31_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram669_right.bind (run row27686Orientation.signs 32 0x90656094957496a390a35493a9539753a6539562965264526352605264a196b898b6529661a592a3a6939673a6537653956296526352763297318621a940914086b9529661a592a390a3987396739573a2738273527381732173a65376536352763287a16371973142703270a9409740914042a787a396a390a3a27352738173a07363527632a371637170313270))).map Grid.toRows)
private def box27686_31_gram671_run0 : Option (Grid 12) := box27686_31_gram671_run0Rows.map Grid.ofRows
private theorem box27686_31_gram671_run0_eq : (box27686_31_gram669_right.bind (run row27686Orientation.signs 32 0x90656094957496a390a35493a9539753a6539562965264526352605264a196b898b6529661a592a3a6939673a6537653956296526352763297318621a940914086b9529661a592a390a3987396739573a2738273527381732173a65376536352763287a16371973142703270a9409740914042a787a396a390a3a27352738173a07363527632a371637170313270)) = box27686_31_gram671_run0 := by decide +kernel

private def box27686_31_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram671_run0.bind (run row27686Orientation.signs 32 0x90656094957496a390a35493a9539753a6539562965264526352605264a196b898b6529661a592a3a6939673a6537653956296526352763297318621a940914086b9529661a592a390a398739673))).map Grid.toRows)
private def box27686_31_gram671_run32 : Option (Grid 12) := box27686_31_gram671_run32Rows.map Grid.ofRows
private theorem box27686_31_gram671_run32_eq : (box27686_31_gram671_run0.bind (run row27686Orientation.signs 32 0x90656094957496a390a35493a9539753a6539562965264526352605264a196b898b6529661a592a3a6939673a6537653956296526352763297318621a940914086b9529661a592a390a398739673)) = box27686_31_gram671_run32 := by decide +kernel

private def box27686_31_gram671_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram671_run32.bind (run row27686Orientation.signs 7 0x90656094957496a390a35493a953))).map Grid.toRows)
private def box27686_31_gram671_run64 : Option (Grid 12) := box27686_31_gram671_run64Rows.map Grid.ofRows
private theorem box27686_31_gram671_run64_eq : (box27686_31_gram671_run32.bind (run row27686Orientation.signs 7 0x90656094957496a390a35493a953)) = box27686_31_gram671_run64 := by decide +kernel

private theorem box27686_31_gram671_run : box27686_31_gram669_right.bind (run row27686Orientation.signs 71 0x90656094957496a390a35493a9539753a6539562965264526352605264a196b898b6529661a592a3a6939673a6537653956296526352763297318621a940914086b9529661a592a390a3987396739573a2738273527381732173a65376536352763287a16371973142703270a9409740914042a787a396a390a3a27352738173a07363527632a371637170313270) = box27686_31_gram671_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x90656094957496a390a35493a9539753a6539562965264526352605264a196b898b6529661a592a3a6939673a6537653956296526352763297318621a940914086b9529661a592a390a3987396739573a2738273527381732173a65376536352763287a16371973142703270a9409740914042a787a396a390a3a27352738173a07363527632a371637170313270 box27686_31_gram671_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x90656094957496a390a35493a9539753a6539562965264526352605264a196b898b6529661a592a3a6939673a6537653956296526352763297318621a940914086b9529661a592a390a398739673 box27686_31_gram671_run32_eq (box27686_31_gram671_run64_eq))

def box27686_31_gram671 : Tree 12 := .close 71 0x90656094957496a390a35493a9539753a6539562965264526352605264a196b898b6529661a592a3a6939673a6537653956296526352763297318621a940914086b9529661a592a390a3987396739573a2738273527381732173a65376536352763287a16371973142703270a9409740914042a787a396a390a3a27352738173a07363527632a371637170313270
private theorem box27686_31_gram671_checked : box27686_31_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram669_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram671_run (by decide +kernel)

def box27686_31_gram669 : Tree 12 := .split 50 0xa940961061a5a67590a3a653635260527632527363529571504132a0a9409740632090a39283a2735273605254719741a041503140313270a940984064a5a67587a380a38493a98382735273a0738073914387a175a1a4718471a3716371537143717031 3 7 (-30112636682788) box27686_31_gram670 box27686_31_gram671
private theorem box27686_31_gram669_checked : box27686_31_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram665_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram669_run box27686_31_gram669_left_eq box27686_31_gram669_right_eq box27686_31_gram670_checked box27686_31_gram671_checked

def box27686_31_gram665 : Tree 12 := .split 2 0x87a175a1 1 7 (-93331737768461) box27686_31_gram666 box27686_31_gram669
private theorem box27686_31_gram665_checked : box27686_31_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram657_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram665_run box27686_31_gram665_left_eq box27686_31_gram665_right_eq box27686_31_gram666_checked box27686_31_gram669_checked

def box27686_31_gram657 : Tree 12 := .split 6 0x8471327087a38493a3717031 1 10 (129777259054873) box27686_31_gram658 box27686_31_gram665
private theorem box27686_31_gram657_checked : box27686_31_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram657_run box27686_31_gram657_left_eq box27686_31_gram657_right_eq box27686_31_gram658_checked box27686_31_gram665_checked

def box27686_31_gram655 : Tree 12 := .split 5 0x98314031914343717341 3 7 (-35596339593504) box27686_31_gram656 box27686_31_gram657
theorem box27686_31_gram655_checked : box27686_31_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram637_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram655_run box27686_31_gram655_left_eq box27686_31_gram655_right_eq box27686_31_gram656_checked box27686_31_gram657_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
