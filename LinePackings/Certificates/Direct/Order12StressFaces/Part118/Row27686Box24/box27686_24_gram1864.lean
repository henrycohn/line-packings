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
private def box27686_24_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1840_right.bind (run row27686Orientation.signs 7 0x2130217332102173213043a7a371))).map Grid.toRows)
private def box27686_24_gram1864_run0 : Option (Grid 12) := box27686_24_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1864_run0_eq : (box27686_24_gram1840_right.bind (run row27686Orientation.signs 7 0x2130217332102173213043a7a371)) = box27686_24_gram1864_run0 := by decide +kernel

private theorem box27686_24_gram1864_run : box27686_24_gram1840_right.bind (run row27686Orientation.signs 7 0x2130217332102173213043a7a371) = box27686_24_gram1864_run0 :=
  box27686_24_gram1864_run0_eq

private def box27686_24_gram1864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1864_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1864_left : Option (Grid 12) := box27686_24_gram1864_leftRows.map Grid.ofRows
private theorem box27686_24_gram1864_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1864_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1864_left := by decide +kernel

private def box27686_24_gram1864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1864_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1864_right : Option (Grid 12) := box27686_24_gram1864_rightRows.map Grid.ofRows
private theorem box27686_24_gram1864_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1864_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1864_right := by decide +kernel

private def box27686_24_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1864_left.bind (run row27686Orientation.signs 6 0x32706372a072537170313210))).map Grid.toRows)
private def box27686_24_gram1865_run0 : Option (Grid 12) := box27686_24_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1865_run0_eq : (box27686_24_gram1864_left.bind (run row27686Orientation.signs 6 0x32706372a072537170313210)) = box27686_24_gram1865_run0 := by decide +kernel

private theorem box27686_24_gram1865_run : box27686_24_gram1864_left.bind (run row27686Orientation.signs 6 0x32706372a072537170313210) = box27686_24_gram1865_run0 :=
  box27686_24_gram1865_run0_eq

private def box27686_24_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1865_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1865_left : Option (Grid 12) := box27686_24_gram1865_leftRows.map Grid.ofRows
private theorem box27686_24_gram1865_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1865_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1865_left := by decide +kernel

private def box27686_24_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1865_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1865_right : Option (Grid 12) := box27686_24_gram1865_rightRows.map Grid.ofRows
private theorem box27686_24_gram1865_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1865_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1865_right := by decide +kernel

private def box27686_24_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1865_left.bind (run row27686Orientation.signs 7 0x5273537187a387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1866_run0 : Option (Grid 12) := box27686_24_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1866_run0_eq : (box27686_24_gram1865_left.bind (run row27686Orientation.signs 7 0x5273537187a387a175a1a471a371)) = box27686_24_gram1866_run0 := by decide +kernel

private theorem box27686_24_gram1866_run : box27686_24_gram1865_left.bind (run row27686Orientation.signs 7 0x5273537187a387a175a1a471a371) = box27686_24_gram1866_run0 :=
  box27686_24_gram1866_run0_eq

private def box27686_24_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1866_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1866_left : Option (Grid 12) := box27686_24_gram1866_leftRows.map Grid.ofRows
private theorem box27686_24_gram1866_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1866_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1866_left := by decide +kernel

private def box27686_24_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1866_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1866_right : Option (Grid 12) := box27686_24_gram1866_rightRows.map Grid.ofRows
private theorem box27686_24_gram1866_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1866_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1866_right := by decide +kernel

private def box27686_24_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1866_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182618621762186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1867_run0 : Option (Grid 12) := box27686_24_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1867_run0_eq : (box27686_24_gram1866_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182618621762186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270)) = box27686_24_gram1867_run0 := by decide +kernel

private def box27686_24_gram1867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1867_run0.bind (run row27686Orientation.signs 16 0x409884a798b687a3a3828732967182618621762186b996b898b66175a2738273))).map Grid.toRows)
private def box27686_24_gram1867_run32 : Option (Grid 12) := box27686_24_gram1867_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1867_run32_eq : (box27686_24_gram1867_run0.bind (run row27686Orientation.signs 16 0x409884a798b687a3a3828732967182618621762186b996b898b66175a2738273)) = box27686_24_gram1867_run32 := by decide +kernel

private theorem box27686_24_gram1867_run : box27686_24_gram1866_left.bind (run row27686Orientation.signs 48 0x409884a798b687a3a3828732967182618621762186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270) = box27686_24_gram1867_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409884a798b687a3a3828732967182618621762186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270 box27686_24_gram1867_run0_eq (box27686_24_gram1867_run32_eq)

def box27686_24_gram1867 : Tree 12 := .close 48 0x409884a798b687a3a3828732967182618621762186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270
private theorem box27686_24_gram1867_checked : box27686_24_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1866_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1867_run (by decide +kernel)

private def box27686_24_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1866_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b661759671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1868_run0 : Option (Grid 12) := box27686_24_gram1868_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1868_run0_eq : (box27686_24_gram1866_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b661759671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270)) = box27686_24_gram1868_run0 := by decide +kernel

private def box27686_24_gram1868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1868_run0.bind (run row27686Orientation.signs 6 0x108380728162826186b996b8))).map Grid.toRows)
private def box27686_24_gram1868_run32 : Option (Grid 12) := box27686_24_gram1868_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1868_run32_eq : (box27686_24_gram1868_run0.bind (run row27686Orientation.signs 6 0x108380728162826186b996b8)) = box27686_24_gram1868_run32 := by decide +kernel

private theorem box27686_24_gram1868_run : box27686_24_gram1866_right.bind (run row27686Orientation.signs 38 0x108380728162826186b996b898b661759671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270) = box27686_24_gram1868_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x108380728162826186b996b898b661759671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270 box27686_24_gram1868_run0_eq (box27686_24_gram1868_run32_eq)

def box27686_24_gram1868 : Tree 12 := .close 38 0x108380728162826186b996b898b661759671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270
private theorem box27686_24_gram1868_checked : box27686_24_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1866_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1868_run (by decide +kernel)

def box27686_24_gram1866 : Tree 12 := .split 7 0x5273537187a387a175a1a471a371 3 7 (60637848726196) box27686_24_gram1867 box27686_24_gram1868
private theorem box27686_24_gram1866_checked : box27686_24_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1865_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1866_run box27686_24_gram1866_left_eq box27686_24_gram1866_right_eq box27686_24_gram1867_checked box27686_24_gram1868_checked

private def box27686_24_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1865_right.bind (run row27686Orientation.signs 16 0x32a061a5a2732173a65376536352547132a0a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1869_run0 : Option (Grid 12) := box27686_24_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1869_run0_eq : (box27686_24_gram1865_right.bind (run row27686Orientation.signs 16 0x32a061a5a2732173a65376536352547132a0a2735273a07387a175a1a471a371)) = box27686_24_gram1869_run0 := by decide +kernel

private theorem box27686_24_gram1869_run : box27686_24_gram1865_right.bind (run row27686Orientation.signs 16 0x32a061a5a2732173a65376536352547132a0a2735273a07387a175a1a471a371) = box27686_24_gram1869_run0 :=
  box27686_24_gram1869_run0_eq

private def box27686_24_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1869_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1869_left : Option (Grid 12) := box27686_24_gram1869_leftRows.map Grid.ofRows
private theorem box27686_24_gram1869_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1869_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1869_left := by decide +kernel

private def box27686_24_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1869_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1869_right : Option (Grid 12) := box27686_24_gram1869_rightRows.map Grid.ofRows
private theorem box27686_24_gram1869_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1869_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1869_right := by decide +kernel

private def box27686_24_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1869_left.bind (run row27686Orientation.signs 32 0x716575a36173a38276326371826186b963b996b8b39898b686b996b898b696718621984086b984a798b66175217387a196718621762132a0984084a7617582a3a27381732173807387a182a19731762132a06175a27382738173217391434031762132a043a787a3a2732173a073a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram1870_run0 : Option (Grid 12) := box27686_24_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1870_run0_eq : (box27686_24_gram1869_left.bind (run row27686Orientation.signs 32 0x716575a36173a38276326371826186b963b996b8b39898b686b996b898b696718621984086b984a798b66175217387a196718621762132a0984084a7617582a3a27381732173807387a182a19731762132a06175a27382738173217391434031762132a043a787a3a2732173a073a072a371537143717031)) = box27686_24_gram1870_run0 := by decide +kernel

private def box27686_24_gram1870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1870_run0.bind (run row27686Orientation.signs 28 0x716575a36173a38276326371826186b963b996b8b39898b686b996b898b696718621984086b984a798b66175217387a196718621762132a0))).map Grid.toRows)
private def box27686_24_gram1870_run32 : Option (Grid 12) := box27686_24_gram1870_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1870_run32_eq : (box27686_24_gram1870_run0.bind (run row27686Orientation.signs 28 0x716575a36173a38276326371826186b963b996b8b39898b686b996b898b696718621984086b984a798b66175217387a196718621762132a0)) = box27686_24_gram1870_run32 := by decide +kernel

private theorem box27686_24_gram1870_run : box27686_24_gram1869_left.bind (run row27686Orientation.signs 60 0x716575a36173a38276326371826186b963b996b8b39898b686b996b898b696718621984086b984a798b66175217387a196718621762132a0984084a7617582a3a27381732173807387a182a19731762132a06175a27382738173217391434031762132a043a787a3a2732173a073a072a371537143717031) = box27686_24_gram1870_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x716575a36173a38276326371826186b963b996b8b39898b686b996b898b696718621984086b984a798b66175217387a196718621762132a0984084a7617582a3a27381732173807387a182a19731762132a06175a27382738173217391434031762132a043a787a3a2732173a073a072a371537143717031 box27686_24_gram1870_run0_eq (box27686_24_gram1870_run32_eq)

def box27686_24_gram1870 : Tree 12 := .close 60 0x716575a36173a38276326371826186b963b996b8b39898b686b996b898b696718621984086b984a798b66175217387a196718621762132a0984084a7617582a3a27381732173807387a182a19731762132a06175a27382738173217391434031762132a043a787a3a2732173a073a072a371537143717031
private theorem box27686_24_gram1870_checked : box27686_24_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1869_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1870_run (by decide +kernel)

private def box27686_24_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1869_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617560726052967164718621762186b996b898b6617582a3a27352738173217387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a76175957487a3a2732173a07350739143a072a3715371437170317621))).map Grid.toRows)
private def box27686_24_gram1871_run0 : Option (Grid 12) := box27686_24_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1871_run0_eq : (box27686_24_gram1869_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617560726052967164718621762186b996b898b6617582a3a27352738173217387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a76175957487a3a2732173a07350739143a072a3715371437170317621)) = box27686_24_gram1871_run0 := by decide +kernel

private def box27686_24_gram1871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1871_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617560726052967164718621762186b996b898b6617582a3a27352738173217387a1967197318621762198a032a0a940617582a3))).map Grid.toRows)
private def box27686_24_gram1871_run32 : Option (Grid 12) := box27686_24_gram1871_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1871_run32_eq : (box27686_24_gram1871_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617560726052967164718621762186b996b898b6617582a3a27352738173217387a1967197318621762198a032a0a940617582a3)) = box27686_24_gram1871_run32 := by decide +kernel

private theorem box27686_24_gram1871_run : box27686_24_gram1869_right.bind (run row27686Orientation.signs 64 0x6431649063b996b8b39898b6617560726052967164718621762186b996b898b6617582a3a27352738173217387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a76175957487a3a2732173a07350739143a072a3715371437170317621) = box27686_24_gram1871_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x6431649063b996b8b39898b6617560726052967164718621762186b996b898b6617582a3a27352738173217387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a76175957487a3a2732173a07350739143a072a3715371437170317621 box27686_24_gram1871_run0_eq (box27686_24_gram1871_run32_eq)

def box27686_24_gram1871 : Tree 12 := .close 64 0x6431649063b996b8b39898b6617560726052967164718621762186b996b898b6617582a3a27352738173217387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a76175957487a3a2732173a07350739143a072a3715371437170317621
private theorem box27686_24_gram1871_checked : box27686_24_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1869_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1871_run (by decide +kernel)

def box27686_24_gram1869 : Tree 12 := .split 16 0x32a061a5a2732173a65376536352547132a0a2735273a07387a175a1a471a371 3 7 (60637848726196) box27686_24_gram1870 box27686_24_gram1871
private theorem box27686_24_gram1869_checked : box27686_24_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1865_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1869_run box27686_24_gram1869_left_eq box27686_24_gram1869_right_eq box27686_24_gram1870_checked box27686_24_gram1871_checked

def box27686_24_gram1865 : Tree 12 := .split 6 0x32706372a072537170313210 1 10 (128537770835581) box27686_24_gram1866 box27686_24_gram1869
private theorem box27686_24_gram1865_checked : box27686_24_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1864_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1865_run box27686_24_gram1865_left_eq box27686_24_gram1865_right_eq box27686_24_gram1866_checked box27686_24_gram1869_checked

private def box27686_24_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1864_right.bind (run row27686Orientation.signs 26 0x7621213032102130321061a52173a65376536352537121306320321052732173a072607275a15471a37153714371703121303210))).map Grid.toRows)
private def box27686_24_gram1872_run0 : Option (Grid 12) := box27686_24_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1872_run0_eq : (box27686_24_gram1864_right.bind (run row27686Orientation.signs 26 0x7621213032102130321061a52173a65376536352537121306320321052732173a072607275a15471a37153714371703121303210)) = box27686_24_gram1872_run0 := by decide +kernel

private theorem box27686_24_gram1872_run : box27686_24_gram1864_right.bind (run row27686Orientation.signs 26 0x7621213032102130321061a52173a65376536352537121306320321052732173a072607275a15471a37153714371703121303210) = box27686_24_gram1872_run0 :=
  box27686_24_gram1872_run0_eq

private def box27686_24_gram1872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1872_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1872_left : Option (Grid 12) := box27686_24_gram1872_leftRows.map Grid.ofRows
private theorem box27686_24_gram1872_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1872_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1872_left := by decide +kernel

private def box27686_24_gram1872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1872_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1872_right : Option (Grid 12) := box27686_24_gram1872_rightRows.map Grid.ofRows
private theorem box27686_24_gram1872_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1872_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1872_right := by decide +kernel

private def box27686_24_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1872_left.bind (run row27686Orientation.signs 9 0x50315371617587a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1873_run0 : Option (Grid 12) := box27686_24_gram1873_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1873_run0_eq : (box27686_24_gram1872_left.bind (run row27686Orientation.signs 9 0x50315371617587a387a175a154a1a471a371)) = box27686_24_gram1873_run0 := by decide +kernel

private theorem box27686_24_gram1873_run : box27686_24_gram1872_left.bind (run row27686Orientation.signs 9 0x50315371617587a387a175a154a1a471a371) = box27686_24_gram1873_run0 :=
  box27686_24_gram1873_run0_eq

private def box27686_24_gram1873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1873_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1873_left : Option (Grid 12) := box27686_24_gram1873_leftRows.map Grid.ofRows
private theorem box27686_24_gram1873_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1873_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1873_left := by decide +kernel

private def box27686_24_gram1873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1873_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1873_right : Option (Grid 12) := box27686_24_gram1873_rightRows.map Grid.ofRows
private theorem box27686_24_gram1873_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1873_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1873_right := by decide +kernel

private def box27686_24_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1873_left.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621762164909840321086b996b898b6967561758273217384a16471a621862176219840321096b898b696756175a9749574827352738173217380739753605287a184a1967195419731862176219840321084a76175a27382735273817321738073914387a182a15031403176212130321043a787a3817321735073a37153717031))).map Grid.toRows)
private def box27686_24_gram1874_run0 : Option (Grid 12) := box27686_24_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1874_run0_eq : (box27686_24_gram1873_left.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621762164909840321086b996b898b6967561758273217384a16471a621862176219840321096b898b696756175a9749574827352738173217380739753605287a184a1967195419731862176219840321084a76175a27382735273817321738073914387a182a15031403176212130321043a787a3817321735073a37153717031)) = box27686_24_gram1874_run0 := by decide +kernel

private def box27686_24_gram1874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1874_run0.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621762164909840321086b996b898b6967561758273217384a16471a621862176219840321096b898b696756175a9749574827352738173217380739753605287a1))).map Grid.toRows)
private def box27686_24_gram1874_run32 : Option (Grid 12) := box27686_24_gram1874_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1874_run32_eq : (box27686_24_gram1874_run0.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621762164909840321086b996b898b6967561758273217384a16471a621862176219840321096b898b696756175a9749574827352738173217380739753605287a1)) = box27686_24_gram1874_run32 := by decide +kernel

private def box27686_24_gram1874_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1874_run32.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621))).map Grid.toRows)
private def box27686_24_gram1874_run64 : Option (Grid 12) := box27686_24_gram1874_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1874_run64_eq : (box27686_24_gram1874_run32.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621)) = box27686_24_gram1874_run64 := by decide +kernel

private def box27686_24_gram1874_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1874_run64.bind (run row27686Orientation.signs 3 0x218686a561a5))).map Grid.toRows)
private def box27686_24_gram1874_run96 : Option (Grid 12) := box27686_24_gram1874_run96Rows.map Grid.ofRows
private theorem box27686_24_gram1874_run96_eq : (box27686_24_gram1874_run64.bind (run row27686Orientation.signs 3 0x218686a561a5)) = box27686_24_gram1874_run96 := by decide +kernel

private theorem box27686_24_gram1874_run : box27686_24_gram1873_left.bind (run row27686Orientation.signs 99 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621762164909840321086b996b898b6967561758273217384a16471a621862176219840321096b898b696756175a9749574827352738173217380739753605287a184a1967195419731862176219840321084a76175a27382735273817321738073914387a182a15031403176212130321043a787a3817321735073a37153717031) = box27686_24_gram1874_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621762164909840321086b996b898b6967561758273217384a16471a621862176219840321096b898b696756175a9749574827352738173217380739753605287a184a1967195419731862176219840321084a76175a27382735273817321738073914387a182a15031403176212130321043a787a3817321735073a37153717031 box27686_24_gram1874_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621762164909840321086b996b898b6967561758273217384a16471a621862176219840321096b898b696756175a9749574827352738173217380739753605287a1 box27686_24_gram1874_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621 box27686_24_gram1874_run64_eq (box27686_24_gram1874_run96_eq)))

def box27686_24_gram1874 : Tree 12 := .close 99 0x218686a561a5a685617585a375a382a3a6938573a27381732173a38287327632637182618541762184909640321086b963b996b8b39898b664a56175a2732173605296718621762164909840321086b996b898b6967561758273217384a16471a621862176219840321096b898b696756175a9749574827352738173217380739753605287a184a1967195419731862176219840321084a76175a27382735273817321738073914387a182a15031403176212130321043a787a3817321735073a37153717031
private theorem box27686_24_gram1874_checked : box27686_24_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1873_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1874_run (by decide +kernel)

private def box27686_24_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1873_right.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b664a5a685608487a3a38260528732826185416490321086b996b898b664a5967586717621984096b898b6967561758573a27382735273217384a1867176219840321096b884a798b6967561758173217380739753605287a1a6719671867164719541973176219840321084a76175817321738073914387a14031762132a043a787a3a273527381732173a0735073a072a37143717031))).map Grid.toRows)
private def box27686_24_gram1875_run0 : Option (Grid 12) := box27686_24_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1875_run0_eq : (box27686_24_gram1873_right.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b664a5a685608487a3a38260528732826185416490321086b996b898b664a5967586717621984096b898b6967561758573a27382735273217384a1867176219840321096b884a798b6967561758173217380739753605287a1a6719671867164719541973176219840321084a76175817321738073914387a14031762132a043a787a3a273527381732173a0735073a072a37143717031)) = box27686_24_gram1875_run0 := by decide +kernel

private def box27686_24_gram1875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1875_run0.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b664a5a685608487a3a38260528732826185416490321086b996b898b664a5967586717621984096b898b6967561758573a27382735273217384a1867176219840321096b884a798b69675617581732173807397536052))).map Grid.toRows)
private def box27686_24_gram1875_run32 : Option (Grid 12) := box27686_24_gram1875_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1875_run32_eq : (box27686_24_gram1875_run0.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b664a5a685608487a3a38260528732826185416490321086b996b898b664a5967586717621984096b898b6967561758573a27382735273217384a1867176219840321096b884a798b69675617581732173807397536052)) = box27686_24_gram1875_run32 := by decide +kernel

private def box27686_24_gram1875_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1875_run32.bind (run row27686Orientation.signs 17 0x6490648086b996b884a798b664a5a685608487a3a382605287328261854164903210))).map Grid.toRows)
private def box27686_24_gram1875_run64 : Option (Grid 12) := box27686_24_gram1875_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1875_run64_eq : (box27686_24_gram1875_run32.bind (run row27686Orientation.signs 17 0x6490648086b996b884a798b664a5a685608487a3a382605287328261854164903210)) = box27686_24_gram1875_run64 := by decide +kernel

private theorem box27686_24_gram1875_run : box27686_24_gram1873_right.bind (run row27686Orientation.signs 81 0x6490648086b996b884a798b664a5a685608487a3a38260528732826185416490321086b996b898b664a5967586717621984096b898b6967561758573a27382735273217384a1867176219840321096b884a798b6967561758173217380739753605287a1a6719671867164719541973176219840321084a76175817321738073914387a14031762132a043a787a3a273527381732173a0735073a072a37143717031) = box27686_24_gram1875_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x6490648086b996b884a798b664a5a685608487a3a38260528732826185416490321086b996b898b664a5967586717621984096b898b6967561758573a27382735273217384a1867176219840321096b884a798b6967561758173217380739753605287a1a6719671867164719541973176219840321084a76175817321738073914387a14031762132a043a787a3a273527381732173a0735073a072a37143717031 box27686_24_gram1875_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x6490648086b996b884a798b664a5a685608487a3a38260528732826185416490321086b996b898b664a5967586717621984096b898b6967561758573a27382735273217384a1867176219840321096b884a798b69675617581732173807397536052 box27686_24_gram1875_run32_eq (box27686_24_gram1875_run64_eq))

def box27686_24_gram1875 : Tree 12 := .close 81 0x6490648086b996b884a798b664a5a685608487a3a38260528732826185416490321086b996b898b664a5967586717621984096b898b6967561758573a27382735273217384a1867176219840321096b884a798b6967561758173217380739753605287a1a6719671867164719541973176219840321084a76175817321738073914387a14031762132a043a787a3a273527381732173a0735073a072a37143717031
private theorem box27686_24_gram1875_checked : box27686_24_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1873_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1875_run (by decide +kernel)

def box27686_24_gram1873 : Tree 12 := .split 9 0x50315371617587a387a175a154a1a471a371 3 7 (60637848726196) box27686_24_gram1874 box27686_24_gram1875
private theorem box27686_24_gram1873_checked : box27686_24_gram1873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1872_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1873_run box27686_24_gram1873_left_eq box27686_24_gram1873_right_eq box27686_24_gram1874_checked box27686_24_gram1875_checked

private def box27686_24_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1872_right.bind (run row27686Orientation.signs 15 0x32a06175a273a051503132a05341a273a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1876_run0 : Option (Grid 12) := box27686_24_gram1876_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1876_run0_eq : (box27686_24_gram1872_right.bind (run row27686Orientation.signs 15 0x32a06175a273a051503132a05341a273a073507387a175a154a1a471a371)) = box27686_24_gram1876_run0 := by decide +kernel

private theorem box27686_24_gram1876_run : box27686_24_gram1872_right.bind (run row27686Orientation.signs 15 0x32a06175a273a051503132a05341a273a073507387a175a154a1a471a371) = box27686_24_gram1876_run0 :=
  box27686_24_gram1876_run0_eq

private def box27686_24_gram1876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1876_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1876_left : Option (Grid 12) := box27686_24_gram1876_leftRows.map Grid.ofRows
private theorem box27686_24_gram1876_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1876_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1876_left := by decide +kernel

private def box27686_24_gram1876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1876_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1876_right : Option (Grid 12) := box27686_24_gram1876_rightRows.map Grid.ofRows
private theorem box27686_24_gram1876_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1876_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1876_right := by decide +kernel

private def box27686_24_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1876_left.bind (run row27686Orientation.signs 9 0x2173403132a043a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_24_gram1877_run0 : Option (Grid 12) := box27686_24_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1877_run0_eq : (box27686_24_gram1876_left.bind (run row27686Orientation.signs 9 0x2173403132a043a7a273a073a072a3717031)) = box27686_24_gram1877_run0 := by decide +kernel

private theorem box27686_24_gram1877_run : box27686_24_gram1876_left.bind (run row27686Orientation.signs 9 0x2173403132a043a7a273a073a072a3717031) = box27686_24_gram1877_run0 :=
  box27686_24_gram1877_run0_eq

private def box27686_24_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1877_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1877_left : Option (Grid 12) := box27686_24_gram1877_leftRows.map Grid.ofRows
private theorem box27686_24_gram1877_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1877_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1877_left := by decide +kernel

private def box27686_24_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1877_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1877_right : Option (Grid 12) := box27686_24_gram1877_rightRows.map Grid.ofRows
private theorem box27686_24_gram1877_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1877_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1877_right := by decide +kernel

private def box27686_24_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1877_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69671867163719731762198a0a940617587a380a32173a0739143a371437170317621))).map Grid.toRows)
private def box27686_24_gram1878_run0 : Option (Grid 12) := box27686_24_gram1878_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1878_run0_eq : (box27686_24_gram1877_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69671867163719731762198a0a940617587a380a32173a0739143a371437170317621)) = box27686_24_gram1878_run0 := by decide +kernel

private theorem box27686_24_gram1878_run : box27686_24_gram1877_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69671867163719731762198a0a940617587a380a32173a0739143a371437170317621) = box27686_24_gram1878_run0 :=
  box27686_24_gram1878_run0_eq

def box27686_24_gram1878 : Tree 12 := .close 21 0x63b996b8b39898b69671867163719731762198a0a940617587a380a32173a0739143a371437170317621
private theorem box27686_24_gram1878_checked : box27686_24_gram1878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1877_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1878_run (by decide +kernel)

private def box27686_24_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1877_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a596758675a97487a385a385739753a37275a163715371954185419731762132a06175a17487a384a3a2732173a0739143a07275a1a4715471a371437170317621))).map Grid.toRows)
private def box27686_24_gram1879_run0 : Option (Grid 12) := box27686_24_gram1879_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1879_run0_eq : (box27686_24_gram1877_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a596758675a97487a385a385739753a37275a163715371954185419731762132a06175a17487a384a3a2732173a0739143a07275a1a4715471a371437170317621)) = box27686_24_gram1879_run0 := by decide +kernel

private def box27686_24_gram1879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1879_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b698a5))).map Grid.toRows)
private def box27686_24_gram1879_run32 : Option (Grid 12) := box27686_24_gram1879_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1879_run32_eq : (box27686_24_gram1879_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b698a5)) = box27686_24_gram1879_run32 := by decide +kernel

private theorem box27686_24_gram1879_run : box27686_24_gram1877_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b698a596758675a97487a385a385739753a37275a163715371954185419731762132a06175a17487a384a3a2732173a0739143a07275a1a4715471a371437170317621) = box27686_24_gram1879_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b698a596758675a97487a385a385739753a37275a163715371954185419731762132a06175a17487a384a3a2732173a0739143a07275a1a4715471a371437170317621 box27686_24_gram1879_run0_eq (box27686_24_gram1879_run32_eq)

def box27686_24_gram1879 : Tree 12 := .close 37 0x63b996b8b39898b698a596758675a97487a385a385739753a37275a163715371954185419731762132a06175a17487a384a3a2732173a0739143a07275a1a4715471a371437170317621
private theorem box27686_24_gram1879_checked : box27686_24_gram1879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1877_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1879_run (by decide +kernel)

def box27686_24_gram1877 : Tree 12 := .split 9 0x2173403132a043a7a273a073a072a3717031 1 7 (-32269963687293) box27686_24_gram1878 box27686_24_gram1879
private theorem box27686_24_gram1877_checked : box27686_24_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1876_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1877_run box27686_24_gram1877_left_eq box27686_24_gram1877_right_eq box27686_24_gram1878_checked box27686_24_gram1879_checked

private def box27686_24_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1876_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a798b69675617587a382a390a3a2738173217380739753a37287a1954197318621762132a0a940984084a7617587a382a380a3a273827381732173a07380739143a37282a153414031762132a043a787a3a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_24_gram1880_run0 : Option (Grid 12) := box27686_24_gram1880_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1880_run0_eq : (box27686_24_gram1876_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a798b69675617587a382a390a3a2738173217380739753a37287a1954197318621762132a0a940984084a7617587a382a380a3a273827381732173a07380739143a37282a153414031762132a043a787a3a2732173a073a072a37143717031)) = box27686_24_gram1880_run0 := by decide +kernel

private def box27686_24_gram1880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1880_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671637186217621984086b996b884a798b69675617587a382a390a3a2738173217380739753a37287a195419731))).map Grid.toRows)
private def box27686_24_gram1880_run32 : Option (Grid 12) := box27686_24_gram1880_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1880_run32_eq : (box27686_24_gram1880_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671637186217621984086b996b884a798b69675617587a382a390a3a2738173217380739753a37287a195419731)) = box27686_24_gram1880_run32 := by decide +kernel

private theorem box27686_24_gram1880_run : box27686_24_gram1876_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b69671637186217621984086b996b884a798b69675617587a382a390a3a2738173217380739753a37287a1954197318621762132a0a940984084a7617587a382a380a3a273827381732173a07380739143a37282a153414031762132a043a787a3a2732173a073a072a37143717031) = box27686_24_gram1880_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b69671637186217621984086b996b884a798b69675617587a382a390a3a2738173217380739753a37287a1954197318621762132a0a940984084a7617587a382a380a3a273827381732173a07380739143a37282a153414031762132a043a787a3a2732173a073a072a37143717031 box27686_24_gram1880_run0_eq (box27686_24_gram1880_run32_eq)

def box27686_24_gram1880 : Tree 12 := .close 59 0x63b996b8b39898b69671637186217621984086b996b884a798b69675617587a382a390a3a2738173217380739753a37287a1954197318621762132a0a940984084a7617587a382a380a3a273827381732173a07380739143a37282a153414031762132a043a787a3a2732173a073a072a37143717031
private theorem box27686_24_gram1880_checked : box27686_24_gram1880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1876_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1880_run (by decide +kernel)

def box27686_24_gram1876 : Tree 12 := .split 15 0x32a06175a273a051503132a05341a273a073507387a175a154a1a471a371 3 7 (60637848726196) box27686_24_gram1877 box27686_24_gram1880
private theorem box27686_24_gram1876_checked : box27686_24_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1872_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1876_run box27686_24_gram1876_left_eq box27686_24_gram1876_right_eq box27686_24_gram1877_checked box27686_24_gram1880_checked

def box27686_24_gram1872 : Tree 12 := .split 26 0x7621213032102130321061a52173a65376536352537121306320321052732173a072607275a15471a37153714371703121303210 1 10 (128537770835581) box27686_24_gram1873 box27686_24_gram1876
private theorem box27686_24_gram1872_checked : box27686_24_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1864_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1872_run box27686_24_gram1872_left_eq box27686_24_gram1872_right_eq box27686_24_gram1873_checked box27686_24_gram1876_checked

def box27686_24_gram1864 : Tree 12 := .split 7 0x2130217332102173213043a7a371 1 7 (-37951765890128) box27686_24_gram1865 box27686_24_gram1872
theorem box27686_24_gram1864_checked : box27686_24_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1840_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1864_run box27686_24_gram1864_left_eq box27686_24_gram1864_right_eq box27686_24_gram1865_checked box27686_24_gram1872_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
