module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram612_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_0_gram652_run0 : Option (Grid 12) := box27686_0_gram652_run0Rows.map Grid.ofRows
private theorem box27686_0_gram652_run0_eq : (box27686_0_gram612_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_0_gram652_run0 := by decide +kernel

private theorem box27686_0_gram652_run : box27686_0_gram612_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_0_gram652_run0 :=
  box27686_0_gram652_run0_eq

private def box27686_0_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram652_run0 0 0 3 7 (82405307794004) false).map Grid.toRows)
private def box27686_0_gram652_left : Option (Grid 12) := box27686_0_gram652_leftRows.map Grid.ofRows
private theorem box27686_0_gram652_left_eq : splitChild? row27686Orientation.signs box27686_0_gram652_run0 0 0 3 7 (82405307794004) false = box27686_0_gram652_left := by decide +kernel

private def box27686_0_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram652_run0 0 0 3 7 (82405307794004) true).map Grid.toRows)
private def box27686_0_gram652_right : Option (Grid 12) := box27686_0_gram652_rightRows.map Grid.ofRows
private theorem box27686_0_gram652_right_eq : splitChild? row27686Orientation.signs box27686_0_gram652_run0 0 0 3 7 (82405307794004) true = box27686_0_gram652_right := by decide +kernel

private def box27686_0_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram652_left.bind (run row27686Orientation.signs 3 0x507375a37031))).map Grid.toRows)
private def box27686_0_gram653_run0 : Option (Grid 12) := box27686_0_gram653_run0Rows.map Grid.ofRows
private theorem box27686_0_gram653_run0_eq : (box27686_0_gram652_left.bind (run row27686Orientation.signs 3 0x507375a37031)) = box27686_0_gram653_run0 := by decide +kernel

private theorem box27686_0_gram653_run : box27686_0_gram652_left.bind (run row27686Orientation.signs 3 0x507375a37031) = box27686_0_gram653_run0 :=
  box27686_0_gram653_run0_eq

private def box27686_0_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram653_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
private def box27686_0_gram653_left : Option (Grid 12) := box27686_0_gram653_leftRows.map Grid.ofRows
private theorem box27686_0_gram653_left_eq : splitChild? row27686Orientation.signs box27686_0_gram653_run0 0 0 1 10 (180177260714721) false = box27686_0_gram653_left := by decide +kernel

private def box27686_0_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram653_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
private def box27686_0_gram653_right : Option (Grid 12) := box27686_0_gram653_rightRows.map Grid.ofRows
private theorem box27686_0_gram653_right_eq : splitChild? row27686Orientation.signs box27686_0_gram653_run0 0 0 1 10 (180177260714721) true = box27686_0_gram653_right := by decide +kernel

private def box27686_0_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram653_left.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_0_gram654_run0 : Option (Grid 12) := box27686_0_gram654_run0Rows.map Grid.ofRows
private theorem box27686_0_gram654_run0_eq : (box27686_0_gram653_left.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_0_gram654_run0 := by decide +kernel

private theorem box27686_0_gram654_run : box27686_0_gram653_left.bind (run row27686Orientation.signs 1 0x61a5) = box27686_0_gram654_run0 :=
  box27686_0_gram654_run0_eq

private def box27686_0_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram654_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram654_left : Option (Grid 12) := box27686_0_gram654_leftRows.map Grid.ofRows
private theorem box27686_0_gram654_left_eq : splitChild? row27686Orientation.signs box27686_0_gram654_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram654_left := by decide +kernel

private def box27686_0_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram654_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram654_right : Option (Grid 12) := box27686_0_gram654_rightRows.map Grid.ofRows
private theorem box27686_0_gram654_right_eq : splitChild? row27686Orientation.signs box27686_0_gram654_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram654_right := by decide +kernel

private def box27686_0_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram654_left.bind (run row27686Orientation.signs 4 0xa175753171a57531))).map Grid.toRows)
private def box27686_0_gram655_run0 : Option (Grid 12) := box27686_0_gram655_run0Rows.map Grid.ofRows
private theorem box27686_0_gram655_run0_eq : (box27686_0_gram654_left.bind (run row27686Orientation.signs 4 0xa175753171a57531)) = box27686_0_gram655_run0 := by decide +kernel

private theorem box27686_0_gram655_run : box27686_0_gram654_left.bind (run row27686Orientation.signs 4 0xa175753171a57531) = box27686_0_gram655_run0 :=
  box27686_0_gram655_run0_eq

def box27686_0_gram655 : Tree 12 := .close 4 0xa175753171a57531
private theorem box27686_0_gram655_checked : box27686_0_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram654_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram655_run (by decide +kernel)

private def box27686_0_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram654_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_0_gram656_run0 : Option (Grid 12) := box27686_0_gram656_run0Rows.map Grid.ofRows
private theorem box27686_0_gram656_run0_eq : (box27686_0_gram654_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_0_gram656_run0 := by decide +kernel

private theorem box27686_0_gram656_run : box27686_0_gram654_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_0_gram656_run0 :=
  box27686_0_gram656_run0_eq

private def box27686_0_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram656_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram656_left : Option (Grid 12) := box27686_0_gram656_leftRows.map Grid.ofRows
private theorem box27686_0_gram656_left_eq : splitChild? row27686Orientation.signs box27686_0_gram656_run0 0 0 3 7 (70248578464206) false = box27686_0_gram656_left := by decide +kernel

private def box27686_0_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram656_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram656_right : Option (Grid 12) := box27686_0_gram656_rightRows.map Grid.ofRows
private theorem box27686_0_gram656_right_eq : splitChild? row27686Orientation.signs box27686_0_gram656_run0 0 0 3 7 (70248578464206) true = box27686_0_gram656_right := by decide +kernel

private def box27686_0_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram656_left.bind (run row27686Orientation.signs 13 0xa273a341973132a043a7a273a051a3415031327043a753717031))).map Grid.toRows)
private def box27686_0_gram657_run0 : Option (Grid 12) := box27686_0_gram657_run0Rows.map Grid.ofRows
private theorem box27686_0_gram657_run0_eq : (box27686_0_gram656_left.bind (run row27686Orientation.signs 13 0xa273a341973132a043a7a273a051a3415031327043a753717031)) = box27686_0_gram657_run0 := by decide +kernel

private theorem box27686_0_gram657_run : box27686_0_gram656_left.bind (run row27686Orientation.signs 13 0xa273a341973132a043a7a273a051a3415031327043a753717031) = box27686_0_gram657_run0 :=
  box27686_0_gram657_run0_eq

private def box27686_0_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram657_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram657_left : Option (Grid 12) := box27686_0_gram657_leftRows.map Grid.ofRows
private theorem box27686_0_gram657_left_eq : splitChild? row27686Orientation.signs box27686_0_gram657_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram657_left := by decide +kernel

private def box27686_0_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram657_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram657_right : Option (Grid 12) := box27686_0_gram657_rightRows.map Grid.ofRows
private theorem box27686_0_gram657_right_eq : splitChild? row27686Orientation.signs box27686_0_gram657_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram657_right := by decide +kernel

private def box27686_0_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram657_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637563949671645154318621762182a761a581939873a62161a58793a621984097409140213084a732a721a761a5a67587a375a3a27382738073914376a2a3414031327043a732a787a3a471a371537143717031))).map Grid.toRows)
private def box27686_0_gram658_run0 : Option (Grid 12) := box27686_0_gram658_run0Rows.map Grid.ofRows
private theorem box27686_0_gram658_run0_eq : (box27686_0_gram657_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637563949671645154318621762182a761a581939873a62161a58793a621984097409140213084a732a721a761a5a67587a375a3a27382738073914376a2a3414031327043a732a787a3a471a371537143717031)) = box27686_0_gram658_run0 := by decide +kernel

private def box27686_0_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram658_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637563949671645154318621762182a761a58193))).map Grid.toRows)
private def box27686_0_gram658_run32 : Option (Grid 12) := box27686_0_gram658_run32Rows.map Grid.ofRows
private theorem box27686_0_gram658_run32_eq : (box27686_0_gram658_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637563949671645154318621762182a761a58193)) = box27686_0_gram658_run32 := by decide +kernel

private theorem box27686_0_gram658_run : box27686_0_gram657_left.bind (run row27686Orientation.signs 45 0x63b8b39898b6637563949671645154318621762182a761a581939873a62161a58793a621984097409140213084a732a721a761a5a67587a375a3a27382738073914376a2a3414031327043a732a787a3a471a371537143717031) = box27686_0_gram658_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b6637563949671645154318621762182a761a581939873a62161a58793a621984097409140213084a732a721a761a5a67587a375a3a27382738073914376a2a3414031327043a732a787a3a471a371537143717031 box27686_0_gram658_run0_eq (box27686_0_gram658_run32_eq)

def box27686_0_gram658 : Tree 12 := .close 45 0x63b8b39898b6637563949671645154318621762182a761a581939873a62161a58793a621984097409140213084a732a721a761a5a67587a375a3a27382738073914376a2a3414031327043a732a787a3a471a371537143717031
private theorem box27686_0_gram658_checked : box27686_0_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram657_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram658_run (by decide +kernel)

private def box27686_0_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram657_right.bind (run row27686Orientation.signs 32 0x21656194917497a352a36493a983a273a372967164715371526176216421a3216321a9409840974091402130321084a743a721a761a5a67597a387a375a390a3a983a2739143a472a37242314031a62132a0a94098402130321084a743a732a721a761a580a3a273a37263725371a3414031a62132a02130321042a732a721a787a3a2732173a073a07287a175a1a471a3714371703132a0))).map Grid.toRows)
private def box27686_0_gram659_run0 : Option (Grid 12) := box27686_0_gram659_run0Rows.map Grid.ofRows
private theorem box27686_0_gram659_run0_eq : (box27686_0_gram657_right.bind (run row27686Orientation.signs 32 0x21656194917497a352a36493a983a273a372967164715371526176216421a3216321a9409840974091402130321084a743a721a761a5a67597a387a375a390a3a983a2739143a472a37242314031a62132a0a94098402130321084a743a732a721a761a580a3a273a37263725371a3414031a62132a02130321042a732a721a787a3a2732173a073a07287a175a1a471a3714371703132a0)) = box27686_0_gram659_run0 := by decide +kernel

private def box27686_0_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram659_run0.bind (run row27686Orientation.signs 32 0x21656194917497a352a36493a983a273a372967164715371526176216421a3216321a9409840974091402130321084a743a721a761a5a67597a387a375a390a3a983a2739143a472a37242314031a62132a0a94098402130))).map Grid.toRows)
private def box27686_0_gram659_run32 : Option (Grid 12) := box27686_0_gram659_run32Rows.map Grid.ofRows
private theorem box27686_0_gram659_run32_eq : (box27686_0_gram659_run0.bind (run row27686Orientation.signs 32 0x21656194917497a352a36493a983a273a372967164715371526176216421a3216321a9409840974091402130321084a743a721a761a5a67597a387a375a390a3a983a2739143a472a37242314031a62132a0a94098402130)) = box27686_0_gram659_run32 := by decide +kernel

private def box27686_0_gram659_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram659_run32.bind (run row27686Orientation.signs 12 0x21656194917497a352a36493a983a273a372967164715371))).map Grid.toRows)
private def box27686_0_gram659_run64 : Option (Grid 12) := box27686_0_gram659_run64Rows.map Grid.ofRows
private theorem box27686_0_gram659_run64_eq : (box27686_0_gram659_run32.bind (run row27686Orientation.signs 12 0x21656194917497a352a36493a983a273a372967164715371)) = box27686_0_gram659_run64 := by decide +kernel

private theorem box27686_0_gram659_run : box27686_0_gram657_right.bind (run row27686Orientation.signs 76 0x21656194917497a352a36493a983a273a372967164715371526176216421a3216321a9409840974091402130321084a743a721a761a5a67597a387a375a390a3a983a2739143a472a37242314031a62132a0a94098402130321084a743a732a721a761a580a3a273a37263725371a3414031a62132a02130321042a732a721a787a3a2732173a073a07287a175a1a471a3714371703132a0) = box27686_0_gram659_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x21656194917497a352a36493a983a273a372967164715371526176216421a3216321a9409840974091402130321084a743a721a761a5a67597a387a375a390a3a983a2739143a472a37242314031a62132a0a94098402130321084a743a732a721a761a580a3a273a37263725371a3414031a62132a02130321042a732a721a787a3a2732173a073a07287a175a1a471a3714371703132a0 box27686_0_gram659_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x21656194917497a352a36493a983a273a372967164715371526176216421a3216321a9409840974091402130321084a743a721a761a5a67597a387a375a390a3a983a2739143a472a37242314031a62132a0a94098402130 box27686_0_gram659_run32_eq (box27686_0_gram659_run64_eq))

def box27686_0_gram659 : Tree 12 := .close 76 0x21656194917497a352a36493a983a273a372967164715371526176216421a3216321a9409840974091402130321084a743a721a761a5a67597a387a375a390a3a983a2739143a472a37242314031a62132a0a94098402130321084a743a732a721a761a580a3a273a37263725371a3414031a62132a02130321042a732a721a787a3a2732173a073a07287a175a1a471a3714371703132a0
private theorem box27686_0_gram659_checked : box27686_0_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram657_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram659_run (by decide +kernel)

def box27686_0_gram657 : Tree 12 := .split 13 0xa273a341973132a043a7a273a051a3415031327043a753717031 1 7 (-73098229017058) box27686_0_gram658 box27686_0_gram659
private theorem box27686_0_gram657_checked : box27686_0_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram656_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram657_run box27686_0_gram657_left_eq box27686_0_gram657_right_eq box27686_0_gram658_checked box27686_0_gram659_checked

private def box27686_0_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram656_right.bind (run row27686Orientation.signs 10 0xa27332a0a27332a032a7a273a351a05150735371))).map Grid.toRows)
private def box27686_0_gram660_run0 : Option (Grid 12) := box27686_0_gram660_run0Rows.map Grid.ofRows
private theorem box27686_0_gram660_run0_eq : (box27686_0_gram656_right.bind (run row27686Orientation.signs 10 0xa27332a0a27332a032a7a273a351a05150735371)) = box27686_0_gram660_run0 := by decide +kernel

private theorem box27686_0_gram660_run : box27686_0_gram656_right.bind (run row27686Orientation.signs 10 0xa27332a0a27332a032a7a273a351a05150735371) = box27686_0_gram660_run0 :=
  box27686_0_gram660_run0_eq

private def box27686_0_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram660_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram660_left : Option (Grid 12) := box27686_0_gram660_leftRows.map Grid.ofRows
private theorem box27686_0_gram660_left_eq : splitChild? row27686Orientation.signs box27686_0_gram660_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram660_left := by decide +kernel

private def box27686_0_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram660_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram660_right : Option (Grid 12) := box27686_0_gram660_rightRows.map Grid.ofRows
private theorem box27686_0_gram660_right_eq : splitChild? row27686Orientation.signs box27686_0_gram660_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram660_right := by decide +kernel

private def box27686_0_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram660_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_0_gram661_run0 : Option (Grid 12) := box27686_0_gram661_run0Rows.map Grid.ofRows
private theorem box27686_0_gram661_run0_eq : (box27686_0_gram660_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_0_gram661_run0 := by decide +kernel

private theorem box27686_0_gram661_run : box27686_0_gram660_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_0_gram661_run0 :=
  box27686_0_gram661_run0_eq

def box27686_0_gram661 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_0_gram661_checked : box27686_0_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram661_run (by decide +kernel)

private def box27686_0_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram660_right.bind (run row27686Orientation.signs 14 0x312032a721a7a273a372a3212130321032a721a7a273a37132a02130))).map Grid.toRows)
private def box27686_0_gram662_run0 : Option (Grid 12) := box27686_0_gram662_run0Rows.map Grid.ofRows
private theorem box27686_0_gram662_run0_eq : (box27686_0_gram660_right.bind (run row27686Orientation.signs 14 0x312032a721a7a273a372a3212130321032a721a7a273a37132a02130)) = box27686_0_gram662_run0 := by decide +kernel

private theorem box27686_0_gram662_run : box27686_0_gram660_right.bind (run row27686Orientation.signs 14 0x312032a721a7a273a372a3212130321032a721a7a273a37132a02130) = box27686_0_gram662_run0 :=
  box27686_0_gram662_run0_eq

def box27686_0_gram662 : Tree 12 := .close 14 0x312032a721a7a273a372a3212130321032a721a7a273a37132a02130
private theorem box27686_0_gram662_checked : box27686_0_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram660_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram662_run (by decide +kernel)

def box27686_0_gram660 : Tree 12 := .split 10 0xa27332a0a27332a032a7a273a351a05150735371 1 7 (-73098229017058) box27686_0_gram661 box27686_0_gram662
private theorem box27686_0_gram660_checked : box27686_0_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram656_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram660_run box27686_0_gram660_left_eq box27686_0_gram660_right_eq box27686_0_gram661_checked box27686_0_gram662_checked

def box27686_0_gram656 : Tree 12 := .split 2 0x75a1a471 3 7 (70248578464206) box27686_0_gram657 box27686_0_gram660
private theorem box27686_0_gram656_checked : box27686_0_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram654_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram656_run box27686_0_gram656_left_eq box27686_0_gram656_right_eq box27686_0_gram657_checked box27686_0_gram660_checked

def box27686_0_gram654 : Tree 12 := .split 1 0x61a5 1 7 (-84995899205687) box27686_0_gram655 box27686_0_gram656
private theorem box27686_0_gram654_checked : box27686_0_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram653_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram654_run box27686_0_gram654_left_eq box27686_0_gram654_right_eq box27686_0_gram655_checked box27686_0_gram656_checked

private def box27686_0_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram653_right.bind (run row27686Orientation.signs 30 0x735232515231213032a775a352a3a273a351532132a0213032a752a3a273a35132a0a2735371a051a03132a032a775a3a273507370a2a351a051a031))).map Grid.toRows)
private def box27686_0_gram663_run0 : Option (Grid 12) := box27686_0_gram663_run0Rows.map Grid.ofRows
private theorem box27686_0_gram663_run0_eq : (box27686_0_gram653_right.bind (run row27686Orientation.signs 30 0x735232515231213032a775a352a3a273a351532132a0213032a752a3a273a35132a0a2735371a051a03132a032a775a3a273507370a2a351a051a031)) = box27686_0_gram663_run0 := by decide +kernel

private theorem box27686_0_gram663_run : box27686_0_gram653_right.bind (run row27686Orientation.signs 30 0x735232515231213032a775a352a3a273a351532132a0213032a752a3a273a35132a0a2735371a051a03132a032a775a3a273507370a2a351a051a031) = box27686_0_gram663_run0 :=
  box27686_0_gram663_run0_eq

def box27686_0_gram663 : Tree 12 := .close 30 0x735232515231213032a775a352a3a273a351532132a0213032a752a3a273a35132a0a2735371a051a03132a032a775a3a273507370a2a351a051a031
private theorem box27686_0_gram663_checked : box27686_0_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram653_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram663_run (by decide +kernel)

def box27686_0_gram653 : Tree 12 := .split 3 0x507375a37031 1 10 (180177260714721) box27686_0_gram654 box27686_0_gram663
private theorem box27686_0_gram653_checked : box27686_0_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram652_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram653_run box27686_0_gram653_left_eq box27686_0_gram653_right_eq box27686_0_gram654_checked box27686_0_gram663_checked

private def box27686_0_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram652_right.bind (run row27686Orientation.signs 9 0x5073954143a732a775a3a273547175317031))).map Grid.toRows)
private def box27686_0_gram664_run0 : Option (Grid 12) := box27686_0_gram664_run0Rows.map Grid.ofRows
private theorem box27686_0_gram664_run0_eq : (box27686_0_gram652_right.bind (run row27686Orientation.signs 9 0x5073954143a732a775a3a273547175317031)) = box27686_0_gram664_run0 := by decide +kernel

private theorem box27686_0_gram664_run : box27686_0_gram652_right.bind (run row27686Orientation.signs 9 0x5073954143a732a775a3a273547175317031) = box27686_0_gram664_run0 :=
  box27686_0_gram664_run0_eq

private def box27686_0_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram664_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
private def box27686_0_gram664_left : Option (Grid 12) := box27686_0_gram664_leftRows.map Grid.ofRows
private theorem box27686_0_gram664_left_eq : splitChild? row27686Orientation.signs box27686_0_gram664_run0 0 0 1 10 (180177260714721) false = box27686_0_gram664_left := by decide +kernel

private def box27686_0_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram664_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
private def box27686_0_gram664_right : Option (Grid 12) := box27686_0_gram664_rightRows.map Grid.ofRows
private theorem box27686_0_gram664_right_eq : splitChild? row27686Orientation.signs box27686_0_gram664_run0 0 0 1 10 (180177260714721) true = box27686_0_gram664_right := by decide +kernel

private def box27686_0_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram664_left.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273435132a061a554a1a451a051))).map Grid.toRows)
private def box27686_0_gram665_run0 : Option (Grid 12) := box27686_0_gram665_run0Rows.map Grid.ofRows
private theorem box27686_0_gram665_run0_eq : (box27686_0_gram664_left.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273435132a061a554a1a451a051)) = box27686_0_gram665_run0 := by decide +kernel

private theorem box27686_0_gram665_run : box27686_0_gram664_left.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273435132a061a554a1a451a051) = box27686_0_gram665_run0 :=
  box27686_0_gram665_run0_eq

private def box27686_0_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram665_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram665_left : Option (Grid 12) := box27686_0_gram665_leftRows.map Grid.ofRows
private theorem box27686_0_gram665_left_eq : splitChild? row27686Orientation.signs box27686_0_gram665_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram665_left := by decide +kernel

private def box27686_0_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram665_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram665_right : Option (Grid 12) := box27686_0_gram665_rightRows.map Grid.ofRows
private theorem box27686_0_gram665_right_eq : splitChild? row27686Orientation.signs box27686_0_gram665_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram665_right := by decide +kernel

private def box27686_0_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram665_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_0_gram666_run0 : Option (Grid 12) := box27686_0_gram666_run0Rows.map Grid.ofRows
private theorem box27686_0_gram666_run0_eq : (box27686_0_gram665_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_0_gram666_run0 := by decide +kernel

private theorem box27686_0_gram666_run : box27686_0_gram665_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_0_gram666_run0 :=
  box27686_0_gram666_run0_eq

def box27686_0_gram666 : Tree 12 := .close 2 0xa7517531
private theorem box27686_0_gram666_checked : box27686_0_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram665_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram666_run (by decide +kernel)

private def box27686_0_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram665_right.bind (run row27686Orientation.signs 32 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a6218621762163215321a9409840974095402130321084a761a5217487a3a27382735273a0738073a653a37263527032a271427152314031a621632132a021306320321082a732a7217487a3a273527397534271a35143515031602132a0213042a732a7a27354715371a451a35170515431503132a0a273a07375a1a47153714371423132a02130))).map Grid.toRows)
private def box27686_0_gram667_run0 : Option (Grid 12) := box27686_0_gram667_run0Rows.map Grid.ofRows
private theorem box27686_0_gram667_run0_eq : (box27686_0_gram665_right.bind (run row27686Orientation.signs 32 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a6218621762163215321a9409840974095402130321084a761a5217487a3a27382735273a0738073a653a37263527032a271427152314031a621632132a021306320321082a732a7217487a3a273527397534271a35143515031602132a0213042a732a7a27354715371a451a35170515431503132a0a273a07375a1a47153714371423132a02130)) = box27686_0_gram667_run0 := by decide +kernel

private def box27686_0_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram667_run0.bind (run row27686Orientation.signs 32 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a6218621762163215321a9409840974095402130321084a761a5217487a3a27382735273a0738073a653a37263527032a271427152314031a621632132a021306320321082a732a7))).map Grid.toRows)
private def box27686_0_gram667_run32 : Option (Grid 12) := box27686_0_gram667_run32Rows.map Grid.ofRows
private theorem box27686_0_gram667_run32_eq : (box27686_0_gram667_run0.bind (run row27686Orientation.signs 32 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a6218621762163215321a9409840974095402130321084a761a5217487a3a27382735273a0738073a653a37263527032a271427152314031a621632132a021306320321082a732a7)) = box27686_0_gram667_run32 := by decide +kernel

private def box27686_0_gram667_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram667_run32.bind (run row27686Orientation.signs 32 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a621862176216321))).map Grid.toRows)
private def box27686_0_gram667_run64 : Option (Grid 12) := box27686_0_gram667_run64Rows.map Grid.ofRows
private theorem box27686_0_gram667_run64_eq : (box27686_0_gram667_run32.bind (run row27686Orientation.signs 32 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a621862176216321)) = box27686_0_gram667_run64 := by decide +kernel

private def box27686_0_gram667_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram667_run64.bind (run row27686Orientation.signs 8 0x926596a395a392a352a3a273a953a653))).map Grid.toRows)
private def box27686_0_gram667_run96 : Option (Grid 12) := box27686_0_gram667_run96Rows.map Grid.ofRows
private theorem box27686_0_gram667_run96_eq : (box27686_0_gram667_run64.bind (run row27686Orientation.signs 8 0x926596a395a392a352a3a273a953a653)) = box27686_0_gram667_run96 := by decide +kernel

private theorem box27686_0_gram667_run : box27686_0_gram665_right.bind (run row27686Orientation.signs 104 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a6218621762163215321a9409840974095402130321084a761a5217487a3a27382735273a0738073a653a37263527032a271427152314031a621632132a021306320321082a732a7217487a3a273527397534271a35143515031602132a0213042a732a7a27354715371a451a35170515431503132a0a273a07375a1a47153714371423132a02130) = box27686_0_gram667_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a6218621762163215321a9409840974095402130321084a761a5217487a3a27382735273a0738073a653a37263527032a271427152314031a621632132a021306320321082a732a7217487a3a273527397534271a35143515031602132a0213042a732a7a27354715371a451a35170515431503132a0a273a07375a1a47153714371423132a02130 box27686_0_gram667_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a6218621762163215321a9409840974095402130321084a761a5217487a3a27382735273a0738073a653a37263527032a271427152314031a621632132a021306320321082a732a7 box27686_0_gram667_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a621862176216321 box27686_0_gram667_run64_eq (box27686_0_gram667_run96_eq)))

def box27686_0_gram667 : Tree 12 := .close 104 0x926596a395a392a352a3a273a953a653a382a37282615231a6216321532182a0a9402130321086b998b6957661a59675637596a375a352a380a3a273a073a653a472a37270324271a6218621762163215321a9409840974095402130321084a761a5217487a3a27382735273a0738073a653a37263527032a271427152314031a621632132a021306320321082a732a7217487a3a273527397534271a35143515031602132a0213042a732a7a27354715371a451a35170515431503132a0a273a07375a1a47153714371423132a02130
private theorem box27686_0_gram667_checked : box27686_0_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram665_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram667_run (by decide +kernel)

def box27686_0_gram665 : Tree 12 := .split 11 0xa27332a0a27332a0a273435132a061a554a1a451a051 1 7 (-84995899205687) box27686_0_gram666 box27686_0_gram667
private theorem box27686_0_gram665_checked : box27686_0_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram664_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram665_run box27686_0_gram665_left_eq box27686_0_gram665_right_eq box27686_0_gram666_checked box27686_0_gram667_checked

private def box27686_0_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram664_right.bind (run row27686Orientation.signs 4 0x753171a575a3a351))).map Grid.toRows)
private def box27686_0_gram668_run0 : Option (Grid 12) := box27686_0_gram668_run0Rows.map Grid.ofRows
private theorem box27686_0_gram668_run0_eq : (box27686_0_gram664_right.bind (run row27686Orientation.signs 4 0x753171a575a3a351)) = box27686_0_gram668_run0 := by decide +kernel

private theorem box27686_0_gram668_run : box27686_0_gram664_right.bind (run row27686Orientation.signs 4 0x753171a575a3a351) = box27686_0_gram668_run0 :=
  box27686_0_gram668_run0_eq

def box27686_0_gram668 : Tree 12 := .close 4 0x753171a575a3a351
private theorem box27686_0_gram668_checked : box27686_0_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram668_run (by decide +kernel)

def box27686_0_gram664 : Tree 12 := .split 9 0x5073954143a732a775a3a273547175317031 1 10 (180177260714721) box27686_0_gram665 box27686_0_gram668
private theorem box27686_0_gram664_checked : box27686_0_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram652_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram664_run box27686_0_gram664_left_eq box27686_0_gram664_right_eq box27686_0_gram665_checked box27686_0_gram668_checked

def box27686_0_gram652 : Tree 12 := .split 2 0x75a1a351 3 7 (82405307794004) box27686_0_gram653 box27686_0_gram664
theorem box27686_0_gram652_checked : box27686_0_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram612_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram652_run box27686_0_gram652_left_eq box27686_0_gram652_right_eq box27686_0_gram653_checked box27686_0_gram664_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
