module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

/-! # Gram checks for row 26365 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_11_gram114_run : box26365_11_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram0_right

private def box26365_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram0_right 0 0 2 4 (-107806747977336) false).map Grid.toRows)
private def box26365_11_gram114_left : Option (Grid 12) := box26365_11_gram114_leftRows.map Grid.ofRows
private theorem box26365_11_gram114_left_eq : splitChild? row26365Orientation.signs box26365_11_gram0_right 0 0 2 4 (-107806747977336) false = box26365_11_gram114_left := by decide +kernel

private def box26365_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram0_right 0 0 2 4 (-107806747977336) true).map Grid.toRows)
private def box26365_11_gram114_right : Option (Grid 12) := box26365_11_gram114_rightRows.map Grid.ofRows
private theorem box26365_11_gram114_right_eq : splitChild? row26365Orientation.signs box26365_11_gram0_right 0 0 2 4 (-107806747977336) true = box26365_11_gram114_right := by decide +kernel

private def box26365_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram114_left.bind (run row26365Orientation.signs 13 0xa261a186a821a261924090418043904284329132423132402140))).map Grid.toRows)
private def box26365_11_gram115_run0 : Option (Grid 12) := box26365_11_gram115_run0Rows.map Grid.ofRows
private theorem box26365_11_gram115_run0_eq : (box26365_11_gram114_left.bind (run row26365Orientation.signs 13 0xa261a186a821a261924090418043904284329132423132402140)) = box26365_11_gram115_run0 := by decide +kernel

private theorem box26365_11_gram115_run : box26365_11_gram114_left.bind (run row26365Orientation.signs 13 0xa261a186a821a261924090418043904284329132423132402140) = box26365_11_gram115_run0 :=
  box26365_11_gram115_run0_eq

private def box26365_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram115_run0 0 0 2 9 (-76566619232735) false).map Grid.toRows)
private def box26365_11_gram115_left : Option (Grid 12) := box26365_11_gram115_leftRows.map Grid.ofRows
private theorem box26365_11_gram115_left_eq : splitChild? row26365Orientation.signs box26365_11_gram115_run0 0 0 2 9 (-76566619232735) false = box26365_11_gram115_left := by decide +kernel

private def box26365_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram115_run0 0 0 2 9 (-76566619232735) true).map Grid.toRows)
private def box26365_11_gram115_right : Option (Grid 12) := box26365_11_gram115_rightRows.map Grid.ofRows
private theorem box26365_11_gram115_right_eq : splitChild? row26365Orientation.signs box26365_11_gram115_run0 0 0 2 9 (-76566619232735) true = box26365_11_gram115_right := by decide +kernel

private theorem box26365_11_gram116_run : box26365_11_gram115_left.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram115_left :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram115_left

private def box26365_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram115_left 0 0 2 4 (-139985940125674) false).map Grid.toRows)
private def box26365_11_gram116_left : Option (Grid 12) := box26365_11_gram116_leftRows.map Grid.ofRows
private theorem box26365_11_gram116_left_eq : splitChild? row26365Orientation.signs box26365_11_gram115_left 0 0 2 4 (-139985940125674) false = box26365_11_gram116_left := by decide +kernel

private def box26365_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram115_left 0 0 2 4 (-139985940125674) true).map Grid.toRows)
private def box26365_11_gram116_right : Option (Grid 12) := box26365_11_gram116_rightRows.map Grid.ofRows
private theorem box26365_11_gram116_right_eq : splitChild? row26365Orientation.signs box26365_11_gram115_left 0 0 2 4 (-139985940125674) true = box26365_11_gram116_right := by decide +kernel

private def box26365_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram116_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_11_gram117_run0 : Option (Grid 12) := box26365_11_gram117_run0Rows.map Grid.ofRows
private theorem box26365_11_gram117_run0_eq : (box26365_11_gram116_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_11_gram117_run0 := by decide +kernel

private theorem box26365_11_gram117_run : box26365_11_gram116_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_11_gram117_run0 :=
  box26365_11_gram117_run0_eq

def box26365_11_gram117 : Tree 12 := .close 1 0x4120
private theorem box26365_11_gram117_checked : box26365_11_gram117.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram116_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram117_run (by decide +kernel)

private def box26365_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram116_right.bind (run row26365Orientation.signs 11 0xa1656543a26196409140a1866394609296429042a821))).map Grid.toRows)
private def box26365_11_gram118_run0 : Option (Grid 12) := box26365_11_gram118_run0Rows.map Grid.ofRows
private theorem box26365_11_gram118_run0_eq : (box26365_11_gram116_right.bind (run row26365Orientation.signs 11 0xa1656543a26196409140a1866394609296429042a821)) = box26365_11_gram118_run0 := by decide +kernel

private theorem box26365_11_gram118_run : box26365_11_gram116_right.bind (run row26365Orientation.signs 11 0xa1656543a26196409140a1866394609296429042a821) = box26365_11_gram118_run0 :=
  box26365_11_gram118_run0_eq

private def box26365_11_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram118_run0 0 0 2 9 (-96712580723069) false).map Grid.toRows)
private def box26365_11_gram118_left : Option (Grid 12) := box26365_11_gram118_leftRows.map Grid.ofRows
private theorem box26365_11_gram118_left_eq : splitChild? row26365Orientation.signs box26365_11_gram118_run0 0 0 2 9 (-96712580723069) false = box26365_11_gram118_left := by decide +kernel

private def box26365_11_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram118_run0 0 0 2 9 (-96712580723069) true).map Grid.toRows)
private def box26365_11_gram118_right : Option (Grid 12) := box26365_11_gram118_rightRows.map Grid.ofRows
private theorem box26365_11_gram118_right_eq : splitChild? row26365Orientation.signs box26365_11_gram118_run0 0 0 2 9 (-96712580723069) true = box26365_11_gram118_right := by decide +kernel

private def box26365_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram118_left.bind (run row26365Orientation.signs 4 0xa2616340a186a821))).map Grid.toRows)
private def box26365_11_gram119_run0 : Option (Grid 12) := box26365_11_gram119_run0Rows.map Grid.ofRows
private theorem box26365_11_gram119_run0_eq : (box26365_11_gram118_left.bind (run row26365Orientation.signs 4 0xa2616340a186a821)) = box26365_11_gram119_run0 := by decide +kernel

private theorem box26365_11_gram119_run : box26365_11_gram118_left.bind (run row26365Orientation.signs 4 0xa2616340a186a821) = box26365_11_gram119_run0 :=
  box26365_11_gram119_run0_eq

private def box26365_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram119_run0 0 0 2 4 (-123896344051505) false).map Grid.toRows)
private def box26365_11_gram119_left : Option (Grid 12) := box26365_11_gram119_leftRows.map Grid.ofRows
private theorem box26365_11_gram119_left_eq : splitChild? row26365Orientation.signs box26365_11_gram119_run0 0 0 2 4 (-123896344051505) false = box26365_11_gram119_left := by decide +kernel

private def box26365_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram119_run0 0 0 2 4 (-123896344051505) true).map Grid.toRows)
private def box26365_11_gram119_right : Option (Grid 12) := box26365_11_gram119_rightRows.map Grid.ofRows
private theorem box26365_11_gram119_right_eq : splitChild? row26365Orientation.signs box26365_11_gram119_run0 0 0 2 4 (-123896344051505) true = box26365_11_gram119_right := by decide +kernel

private def box26365_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram119_left.bind (run row26365Orientation.signs 32 0x91a5a143a962a281a861a261a341a821a386a186a195a953a962a951a251a821a321934063409140a386a1866394329421945293609296429042a82132402140))).map Grid.toRows)
private def box26365_11_gram120_run0 : Option (Grid 12) := box26365_11_gram120_run0Rows.map Grid.ofRows
private theorem box26365_11_gram120_run0_eq : (box26365_11_gram119_left.bind (run row26365Orientation.signs 32 0x91a5a143a962a281a861a261a341a821a386a186a195a953a962a951a251a821a321934063409140a386a1866394329421945293609296429042a82132402140)) = box26365_11_gram120_run0 := by decide +kernel

private theorem box26365_11_gram120_run : box26365_11_gram119_left.bind (run row26365Orientation.signs 32 0x91a5a143a962a281a861a261a341a821a386a186a195a953a962a951a251a821a321934063409140a386a1866394329421945293609296429042a82132402140) = box26365_11_gram120_run0 :=
  box26365_11_gram120_run0_eq

def box26365_11_gram120 : Tree 12 := .close 32 0x91a5a143a962a281a861a261a341a821a386a186a195a953a962a951a251a821a321934063409140a386a1866394329421945293609296429042a82132402140
private theorem box26365_11_gram120_checked : box26365_11_gram120.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram119_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram120_run (by decide +kernel)

private def box26365_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram119_right.bind (run row26365Orientation.signs 32 0x843181a6a195a962a842a251a297a18691a55293a9538143a962a842a251a321a386a186a165326465938463a253a842a2518460634091406140a386a186529390726042a82163406140321021947094a2647492609296429042))).map Grid.toRows)
private def box26365_11_gram121_run0 : Option (Grid 12) := box26365_11_gram121_run0Rows.map Grid.ofRows
private theorem box26365_11_gram121_run0_eq : (box26365_11_gram119_right.bind (run row26365Orientation.signs 32 0x843181a6a195a962a842a251a297a18691a55293a9538143a962a842a251a321a386a186a165326465938463a253a842a2518460634091406140a386a186529390726042a82163406140321021947094a2647492609296429042)) = box26365_11_gram121_run0 := by decide +kernel

private def box26365_11_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram121_run0.bind (run row26365Orientation.signs 13 0x843181a6a195a962a842a251a297a18691a55293a9538143a962))).map Grid.toRows)
private def box26365_11_gram121_run32 : Option (Grid 12) := box26365_11_gram121_run32Rows.map Grid.ofRows
private theorem box26365_11_gram121_run32_eq : (box26365_11_gram121_run0.bind (run row26365Orientation.signs 13 0x843181a6a195a962a842a251a297a18691a55293a9538143a962)) = box26365_11_gram121_run32 := by decide +kernel

private theorem box26365_11_gram121_run : box26365_11_gram119_right.bind (run row26365Orientation.signs 45 0x843181a6a195a962a842a251a297a18691a55293a9538143a962a842a251a321a386a186a165326465938463a253a842a2518460634091406140a386a186529390726042a82163406140321021947094a2647492609296429042) = box26365_11_gram121_run32 :=
  run_from_eq row26365Orientation.signs 32 13 0x843181a6a195a962a842a251a297a18691a55293a9538143a962a842a251a321a386a186a165326465938463a253a842a2518460634091406140a386a186529390726042a82163406140321021947094a2647492609296429042 box26365_11_gram121_run0_eq (box26365_11_gram121_run32_eq)

def box26365_11_gram121 : Tree 12 := .close 45 0x843181a6a195a962a842a251a297a18691a55293a9538143a962a842a251a321a386a186a165326465938463a253a842a2518460634091406140a386a186529390726042a82163406140321021947094a2647492609296429042
private theorem box26365_11_gram121_checked : box26365_11_gram121.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram119_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram121_run (by decide +kernel)

def box26365_11_gram119 : Tree 12 := .split 4 0xa2616340a186a821 2 4 (-123896344051505) box26365_11_gram120 box26365_11_gram121
private theorem box26365_11_gram119_checked : box26365_11_gram119.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram118_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram119_run box26365_11_gram119_left_eq box26365_11_gram119_right_eq box26365_11_gram120_checked box26365_11_gram121_checked

private def box26365_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram118_right.bind (run row26365Orientation.signs 32 0xa081a041a031803181a6a386a186a195a843a962a261a251a341a18691a5a195a962a061a251a821a321a186a195a962a251a8216140a186a165a253609265a1a951a821a3219640a386a186a253a251a82163406140a386a186a376a16565936092a251a82196406340a186a16565935293769273926092a261a82132909640634091406140a1862194736476927492609296429042a821))).map Grid.toRows)
private def box26365_11_gram122_run0 : Option (Grid 12) := box26365_11_gram122_run0Rows.map Grid.ofRows
private theorem box26365_11_gram122_run0_eq : (box26365_11_gram118_right.bind (run row26365Orientation.signs 32 0xa081a041a031803181a6a386a186a195a843a962a261a251a341a18691a5a195a962a061a251a821a321a186a195a962a251a8216140a186a165a253609265a1a951a821a3219640a386a186a253a251a82163406140a386a186a376a16565936092a251a82196406340a186a16565935293769273926092a261a82132909640634091406140a1862194736476927492609296429042a821)) = box26365_11_gram122_run0 := by decide +kernel

private def box26365_11_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram122_run0.bind (run row26365Orientation.signs 32 0xa081a041a031803181a6a386a186a195a843a962a261a251a341a18691a5a195a962a061a251a821a321a186a195a962a251a8216140a186a165a253609265a1a951a821a3219640a386a186a253a251a82163406140a386))).map Grid.toRows)
private def box26365_11_gram122_run32 : Option (Grid 12) := box26365_11_gram122_run32Rows.map Grid.ofRows
private theorem box26365_11_gram122_run32_eq : (box26365_11_gram122_run0.bind (run row26365Orientation.signs 32 0xa081a041a031803181a6a386a186a195a843a962a261a251a341a18691a5a195a962a061a251a821a321a186a195a962a251a8216140a186a165a253609265a1a951a821a3219640a386a186a253a251a82163406140a386)) = box26365_11_gram122_run32 := by decide +kernel

private def box26365_11_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram122_run32.bind (run row26365Orientation.signs 12 0xa081a041a031803181a6a386a186a195a843a962a261a251))).map Grid.toRows)
private def box26365_11_gram122_run64 : Option (Grid 12) := box26365_11_gram122_run64Rows.map Grid.ofRows
private theorem box26365_11_gram122_run64_eq : (box26365_11_gram122_run32.bind (run row26365Orientation.signs 12 0xa081a041a031803181a6a386a186a195a843a962a261a251)) = box26365_11_gram122_run64 := by decide +kernel

private theorem box26365_11_gram122_run : box26365_11_gram118_right.bind (run row26365Orientation.signs 76 0xa081a041a031803181a6a386a186a195a843a962a261a251a341a18691a5a195a962a061a251a821a321a186a195a962a251a8216140a186a165a253609265a1a951a821a3219640a386a186a253a251a82163406140a386a186a376a16565936092a251a82196406340a186a16565935293769273926092a261a82132909640634091406140a1862194736476927492609296429042a821) = box26365_11_gram122_run64 :=
  run_from_eq row26365Orientation.signs 32 44 0xa081a041a031803181a6a386a186a195a843a962a261a251a341a18691a5a195a962a061a251a821a321a186a195a962a251a8216140a186a165a253609265a1a951a821a3219640a386a186a253a251a82163406140a386a186a376a16565936092a251a82196406340a186a16565935293769273926092a261a82132909640634091406140a1862194736476927492609296429042a821 box26365_11_gram122_run0_eq (run_from_eq row26365Orientation.signs 32 12 0xa081a041a031803181a6a386a186a195a843a962a261a251a341a18691a5a195a962a061a251a821a321a186a195a962a251a8216140a186a165a253609265a1a951a821a3219640a386a186a253a251a82163406140a386 box26365_11_gram122_run32_eq (box26365_11_gram122_run64_eq))

def box26365_11_gram122 : Tree 12 := .close 76 0xa081a041a031803181a6a386a186a195a843a962a261a251a341a18691a5a195a962a061a251a821a321a186a195a962a251a8216140a186a165a253609265a1a951a821a3219640a386a186a253a251a82163406140a386a186a376a16565936092a251a82196406340a186a16565935293769273926092a261a82132909640634091406140a1862194736476927492609296429042a821
private theorem box26365_11_gram122_checked : box26365_11_gram122.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram118_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram122_run (by decide +kernel)

def box26365_11_gram118 : Tree 12 := .split 11 0xa1656543a26196409140a1866394609296429042a821 2 9 (-96712580723069) box26365_11_gram119 box26365_11_gram122
private theorem box26365_11_gram118_checked : box26365_11_gram118.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram116_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram118_run box26365_11_gram118_left_eq box26365_11_gram118_right_eq box26365_11_gram119_checked box26365_11_gram122_checked

def box26365_11_gram116 : Tree 12 := .split 0 0x0 2 4 (-139985940125674) box26365_11_gram117 box26365_11_gram118
private theorem box26365_11_gram116_checked : box26365_11_gram116.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram115_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram116_run box26365_11_gram116_left_eq box26365_11_gram116_right_eq box26365_11_gram117_checked box26365_11_gram118_checked

private def box26365_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram115_right.bind (run row26365Orientation.signs 32 0x8031802181a621a5a195a2935293a9538143a392a962a951a82196402196a386a186a195a2938463a9538143a8b26092a962a3629640634091406140a386a2938463a9536092a3629042a951a82142909640934063409140a386a186a16565936092a251a821964063406140a186a16565935293609293429042a8214290964063406140639432946092964290424290))).map Grid.toRows)
private def box26365_11_gram123_run0 : Option (Grid 12) := box26365_11_gram123_run0Rows.map Grid.ofRows
private theorem box26365_11_gram123_run0_eq : (box26365_11_gram115_right.bind (run row26365Orientation.signs 32 0x8031802181a621a5a195a2935293a9538143a392a962a951a82196402196a386a186a195a2938463a9538143a8b26092a962a3629640634091406140a386a2938463a9536092a3629042a951a82142909640934063409140a386a186a16565936092a251a821964063406140a186a16565935293609293429042a8214290964063406140639432946092964290424290)) = box26365_11_gram123_run0 := by decide +kernel

private def box26365_11_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram123_run0.bind (run row26365Orientation.signs 32 0x8031802181a621a5a195a2935293a9538143a392a962a951a82196402196a386a186a195a2938463a9538143a8b26092a962a3629640634091406140a386a2938463a9536092a3629042a951a8214290))).map Grid.toRows)
private def box26365_11_gram123_run32 : Option (Grid 12) := box26365_11_gram123_run32Rows.map Grid.ofRows
private theorem box26365_11_gram123_run32_eq : (box26365_11_gram123_run0.bind (run row26365Orientation.signs 32 0x8031802181a621a5a195a2935293a9538143a392a962a951a82196402196a386a186a195a2938463a9538143a8b26092a962a3629640634091406140a386a2938463a9536092a3629042a951a8214290)) = box26365_11_gram123_run32 := by decide +kernel

private def box26365_11_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram123_run32.bind (run row26365Orientation.signs 8 0x8031802181a621a5a195a2935293a953))).map Grid.toRows)
private def box26365_11_gram123_run64 : Option (Grid 12) := box26365_11_gram123_run64Rows.map Grid.ofRows
private theorem box26365_11_gram123_run64_eq : (box26365_11_gram123_run32.bind (run row26365Orientation.signs 8 0x8031802181a621a5a195a2935293a953)) = box26365_11_gram123_run64 := by decide +kernel

private theorem box26365_11_gram123_run : box26365_11_gram115_right.bind (run row26365Orientation.signs 72 0x8031802181a621a5a195a2935293a9538143a392a962a951a82196402196a386a186a195a2938463a9538143a8b26092a962a3629640634091406140a386a2938463a9536092a3629042a951a82142909640934063409140a386a186a16565936092a251a821964063406140a186a16565935293609293429042a8214290964063406140639432946092964290424290) = box26365_11_gram123_run64 :=
  run_from_eq row26365Orientation.signs 32 40 0x8031802181a621a5a195a2935293a9538143a392a962a951a82196402196a386a186a195a2938463a9538143a8b26092a962a3629640634091406140a386a2938463a9536092a3629042a951a82142909640934063409140a386a186a16565936092a251a821964063406140a186a16565935293609293429042a8214290964063406140639432946092964290424290 box26365_11_gram123_run0_eq (run_from_eq row26365Orientation.signs 32 8 0x8031802181a621a5a195a2935293a9538143a392a962a951a82196402196a386a186a195a2938463a9538143a8b26092a962a3629640634091406140a386a2938463a9536092a3629042a951a8214290 box26365_11_gram123_run32_eq (box26365_11_gram123_run64_eq))

def box26365_11_gram123 : Tree 12 := .close 72 0x8031802181a621a5a195a2935293a9538143a392a962a951a82196402196a386a186a195a2938463a9538143a8b26092a962a3629640634091406140a386a2938463a9536092a3629042a951a82142909640934063409140a386a186a16565936092a251a821964063406140a186a16565935293609293429042a8214290964063406140639432946092964290424290
private theorem box26365_11_gram123_checked : box26365_11_gram123.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram115_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram123_run (by decide +kernel)

def box26365_11_gram115 : Tree 12 := .split 13 0xa261a186a821a261924090418043904284329132423132402140 2 9 (-76566619232735) box26365_11_gram116 box26365_11_gram123
private theorem box26365_11_gram115_checked : box26365_11_gram115.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram114_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram115_run box26365_11_gram115_left_eq box26365_11_gram115_right_eq box26365_11_gram116_checked box26365_11_gram123_checked

private def box26365_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram114_right.bind (run row26365Orientation.signs 2 0x32808462))).map Grid.toRows)
private def box26365_11_gram124_run0 : Option (Grid 12) := box26365_11_gram124_run0Rows.map Grid.ofRows
private theorem box26365_11_gram124_run0_eq : (box26365_11_gram114_right.bind (run row26365Orientation.signs 2 0x32808462)) = box26365_11_gram124_run0 := by decide +kernel

private theorem box26365_11_gram124_run : box26365_11_gram114_right.bind (run row26365Orientation.signs 2 0x32808462) = box26365_11_gram124_run0 :=
  box26365_11_gram124_run0_eq

private def box26365_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram124_run0 0 0 2 9 (-71177256309251) false).map Grid.toRows)
private def box26365_11_gram124_left : Option (Grid 12) := box26365_11_gram124_leftRows.map Grid.ofRows
private theorem box26365_11_gram124_left_eq : splitChild? row26365Orientation.signs box26365_11_gram124_run0 0 0 2 9 (-71177256309251) false = box26365_11_gram124_left := by decide +kernel

private def box26365_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram124_run0 0 0 2 9 (-71177256309251) true).map Grid.toRows)
private def box26365_11_gram124_right : Option (Grid 12) := box26365_11_gram124_rightRows.map Grid.ofRows
private theorem box26365_11_gram124_right_eq : splitChild? row26365Orientation.signs box26365_11_gram124_run0 0 0 2 9 (-71177256309251) true = box26365_11_gram124_right := by decide +kernel

private theorem box26365_11_gram125_run : box26365_11_gram124_left.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram124_left :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram124_left

private def box26365_11_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram124_left 0 0 2 4 (-68715418450049) false).map Grid.toRows)
private def box26365_11_gram125_left : Option (Grid 12) := box26365_11_gram125_leftRows.map Grid.ofRows
private theorem box26365_11_gram125_left_eq : splitChild? row26365Orientation.signs box26365_11_gram124_left 0 0 2 4 (-68715418450049) false = box26365_11_gram125_left := by decide +kernel

private def box26365_11_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram124_left 0 0 2 4 (-68715418450049) true).map Grid.toRows)
private def box26365_11_gram125_right : Option (Grid 12) := box26365_11_gram125_rightRows.map Grid.ofRows
private theorem box26365_11_gram125_right_eq : splitChild? row26365Orientation.signs box26365_11_gram124_left 0 0 2 4 (-68715418450049) true = box26365_11_gram125_right := by decide +kernel

private def box26365_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram125_left.bind (run row26365Orientation.signs 2 0x96409042))).map Grid.toRows)
private def box26365_11_gram126_run0 : Option (Grid 12) := box26365_11_gram126_run0Rows.map Grid.ofRows
private theorem box26365_11_gram126_run0_eq : (box26365_11_gram125_left.bind (run row26365Orientation.signs 2 0x96409042)) = box26365_11_gram126_run0 := by decide +kernel

private theorem box26365_11_gram126_run : box26365_11_gram125_left.bind (run row26365Orientation.signs 2 0x96409042) = box26365_11_gram126_run0 :=
  box26365_11_gram126_run0_eq

private def box26365_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram126_run0 0 0 2 9 (-94017899261327) false).map Grid.toRows)
private def box26365_11_gram126_left : Option (Grid 12) := box26365_11_gram126_leftRows.map Grid.ofRows
private theorem box26365_11_gram126_left_eq : splitChild? row26365Orientation.signs box26365_11_gram126_run0 0 0 2 9 (-94017899261327) false = box26365_11_gram126_left := by decide +kernel

private def box26365_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram126_run0 0 0 2 9 (-94017899261327) true).map Grid.toRows)
private def box26365_11_gram126_right : Option (Grid 12) := box26365_11_gram126_rightRows.map Grid.ofRows
private theorem box26365_11_gram126_right_eq : splitChild? row26365Orientation.signs box26365_11_gram126_run0 0 0 2 9 (-94017899261327) true = box26365_11_gram126_right := by decide +kernel

private def box26365_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram126_left.bind (run row26365Orientation.signs 32 0xa794a953a742a342a251a321532193402130742042103210a386a18652939072a8428432532193406340324021402130321021945293709260929072329091409130709690726042216096406310709676927492609296429042))).map Grid.toRows)
private def box26365_11_gram127_run0 : Option (Grid 12) := box26365_11_gram127_run0Rows.map Grid.ofRows
private theorem box26365_11_gram127_run0_eq : (box26365_11_gram126_left.bind (run row26365Orientation.signs 32 0xa794a953a742a342a251a321532193402130742042103210a386a18652939072a8428432532193406340324021402130321021945293709260929072329091409130709690726042216096406310709676927492609296429042)) = box26365_11_gram127_run0 := by decide +kernel

private def box26365_11_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram127_run0.bind (run row26365Orientation.signs 13 0xa794a953a742a342a251a321532193402130742042103210a386))).map Grid.toRows)
private def box26365_11_gram127_run32 : Option (Grid 12) := box26365_11_gram127_run32Rows.map Grid.ofRows
private theorem box26365_11_gram127_run32_eq : (box26365_11_gram127_run0.bind (run row26365Orientation.signs 13 0xa794a953a742a342a251a321532193402130742042103210a386)) = box26365_11_gram127_run32 := by decide +kernel

private theorem box26365_11_gram127_run : box26365_11_gram126_left.bind (run row26365Orientation.signs 45 0xa794a953a742a342a251a321532193402130742042103210a386a18652939072a8428432532193406340324021402130321021945293709260929072329091409130709690726042216096406310709676927492609296429042) = box26365_11_gram127_run32 :=
  run_from_eq row26365Orientation.signs 32 13 0xa794a953a742a342a251a321532193402130742042103210a386a18652939072a8428432532193406340324021402130321021945293709260929072329091409130709690726042216096406310709676927492609296429042 box26365_11_gram127_run0_eq (box26365_11_gram127_run32_eq)

def box26365_11_gram127 : Tree 12 := .close 45 0xa794a953a742a342a251a321532193402130742042103210a386a18652939072a8428432532193406340324021402130321021945293709260929072329091409130709690726042216096406310709676927492609296429042
private theorem box26365_11_gram127_checked : box26365_11_gram127.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram126_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram127_run (by decide +kernel)

private def box26365_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram126_right.bind (run row26365Orientation.signs 31 0x20a7a293a953a342a321532121402130a386a186a28452932143a84284326340324032102194609290729132329021609640631070967692609296429042))).map Grid.toRows)
private def box26365_11_gram128_run0 : Option (Grid 12) := box26365_11_gram128_run0Rows.map Grid.ofRows
private theorem box26365_11_gram128_run0_eq : (box26365_11_gram126_right.bind (run row26365Orientation.signs 31 0x20a7a293a953a342a321532121402130a386a186a28452932143a84284326340324032102194609290729132329021609640631070967692609296429042)) = box26365_11_gram128_run0 := by decide +kernel

private theorem box26365_11_gram128_run : box26365_11_gram126_right.bind (run row26365Orientation.signs 31 0x20a7a293a953a342a321532121402130a386a186a28452932143a84284326340324032102194609290729132329021609640631070967692609296429042) = box26365_11_gram128_run0 :=
  box26365_11_gram128_run0_eq

def box26365_11_gram128 : Tree 12 := .close 31 0x20a7a293a953a342a321532121402130a386a186a28452932143a84284326340324032102194609290729132329021609640631070967692609296429042
private theorem box26365_11_gram128_checked : box26365_11_gram128.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram126_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram128_run (by decide +kernel)

def box26365_11_gram126 : Tree 12 := .split 2 0x96409042 2 9 (-94017899261327) box26365_11_gram127 box26365_11_gram128
private theorem box26365_11_gram126_checked : box26365_11_gram126.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram125_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram126_run box26365_11_gram126_left_eq box26365_11_gram126_right_eq box26365_11_gram127_checked box26365_11_gram128_checked

private def box26365_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram125_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_11_gram129_run0 : Option (Grid 12) := box26365_11_gram129_run0Rows.map Grid.ofRows
private theorem box26365_11_gram129_run0_eq : (box26365_11_gram125_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_11_gram129_run0 := by decide +kernel

private theorem box26365_11_gram129_run : box26365_11_gram125_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_11_gram129_run0 :=
  box26365_11_gram129_run0_eq

def box26365_11_gram129 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_11_gram129_checked : box26365_11_gram129.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram125_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram129_run (by decide +kernel)

def box26365_11_gram125 : Tree 12 := .split 0 0x0 2 4 (-68715418450049) box26365_11_gram126 box26365_11_gram129
private theorem box26365_11_gram125_checked : box26365_11_gram125.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram124_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram125_run box26365_11_gram125_left_eq box26365_11_gram125_right_eq box26365_11_gram126_checked box26365_11_gram129_checked

private def box26365_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram124_right.bind (run row26365Orientation.signs 17 0x32402130219442313240213042102194913232402130321021949132213032909062))).map Grid.toRows)
private def box26365_11_gram130_run0 : Option (Grid 12) := box26365_11_gram130_run0Rows.map Grid.ofRows
private theorem box26365_11_gram130_run0_eq : (box26365_11_gram124_right.bind (run row26365Orientation.signs 17 0x32402130219442313240213042102194913232402130321021949132213032909062)) = box26365_11_gram130_run0 := by decide +kernel

private theorem box26365_11_gram130_run : box26365_11_gram124_right.bind (run row26365Orientation.signs 17 0x32402130219442313240213042102194913232402130321021949132213032909062) = box26365_11_gram130_run0 :=
  box26365_11_gram130_run0_eq

private def box26365_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram130_run0 0 0 2 4 (-81649411747396) false).map Grid.toRows)
private def box26365_11_gram130_left : Option (Grid 12) := box26365_11_gram130_leftRows.map Grid.ofRows
private theorem box26365_11_gram130_left_eq : splitChild? row26365Orientation.signs box26365_11_gram130_run0 0 0 2 4 (-81649411747396) false = box26365_11_gram130_left := by decide +kernel

private def box26365_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram130_run0 0 0 2 4 (-81649411747396) true).map Grid.toRows)
private def box26365_11_gram130_right : Option (Grid 12) := box26365_11_gram130_rightRows.map Grid.ofRows
private theorem box26365_11_gram130_right_eq : splitChild? row26365Orientation.signs box26365_11_gram130_run0 0 0 2 4 (-81649411747396) true = box26365_11_gram130_right := by decide +kernel

private def box26365_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram130_left.bind (run row26365Orientation.signs 13 0xa195a9729132a951a2512130a1865293a8428432813232402140))).map Grid.toRows)
private def box26365_11_gram131_run0 : Option (Grid 12) := box26365_11_gram131_run0Rows.map Grid.ofRows
private theorem box26365_11_gram131_run0_eq : (box26365_11_gram130_left.bind (run row26365Orientation.signs 13 0xa195a9729132a951a2512130a1865293a8428432813232402140)) = box26365_11_gram131_run0 := by decide +kernel

private theorem box26365_11_gram131_run : box26365_11_gram130_left.bind (run row26365Orientation.signs 13 0xa195a9729132a951a2512130a1865293a8428432813232402140) = box26365_11_gram131_run0 :=
  box26365_11_gram131_run0_eq

def box26365_11_gram131 : Tree 12 := .close 13 0xa195a9729132a951a2512130a1865293a8428432813232402140
private theorem box26365_11_gram131_checked : box26365_11_gram131.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram130_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram131_run (by decide +kernel)

private def box26365_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram130_right.bind (run row26365Orientation.signs 3 0x214021304210))).map Grid.toRows)
private def box26365_11_gram132_run0 : Option (Grid 12) := box26365_11_gram132_run0Rows.map Grid.ofRows
private theorem box26365_11_gram132_run0_eq : (box26365_11_gram130_right.bind (run row26365Orientation.signs 3 0x214021304210)) = box26365_11_gram132_run0 := by decide +kernel

private theorem box26365_11_gram132_run : box26365_11_gram130_right.bind (run row26365Orientation.signs 3 0x214021304210) = box26365_11_gram132_run0 :=
  box26365_11_gram132_run0_eq

def box26365_11_gram132 : Tree 12 := .close 3 0x214021304210
private theorem box26365_11_gram132_checked : box26365_11_gram132.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram130_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram132_run (by decide +kernel)

def box26365_11_gram130 : Tree 12 := .split 17 0x32402130219442313240213042102194913232402130321021949132213032909062 2 4 (-81649411747396) box26365_11_gram131 box26365_11_gram132
private theorem box26365_11_gram130_checked : box26365_11_gram130.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram124_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram130_run box26365_11_gram130_left_eq box26365_11_gram130_right_eq box26365_11_gram131_checked box26365_11_gram132_checked

def box26365_11_gram124 : Tree 12 := .split 2 0x32808462 2 9 (-71177256309251) box26365_11_gram125 box26365_11_gram130
private theorem box26365_11_gram124_checked : box26365_11_gram124.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram114_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram124_run box26365_11_gram124_left_eq box26365_11_gram124_right_eq box26365_11_gram125_checked box26365_11_gram130_checked

def box26365_11_gram114 : Tree 12 := .split 0 0x0 2 4 (-107806747977336) box26365_11_gram115 box26365_11_gram124
theorem box26365_11_gram114_checked : box26365_11_gram114.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram114_run box26365_11_gram114_left_eq box26365_11_gram114_right_eq box26365_11_gram115_checked box26365_11_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
