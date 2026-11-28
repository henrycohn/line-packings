module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box03.Bounds

/-! # Gram checks for row 27689 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_3_gram5_run : box27689_3_gram4_left.bind (run row27689Orientation.signs 0 0x0) = box27689_3_gram4_left :=
  run_from_zero row27689Orientation.signs 0 box27689_3_gram4_left

private def box27689_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram4_left 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27689_3_gram5_left : Option (Grid 12) := box27689_3_gram5_leftRows.map Grid.ofRows
private theorem box27689_3_gram5_left_eq : splitChild? row27689Orientation.signs box27689_3_gram4_left 0 0 1 7 (-63937605559043) false = box27689_3_gram5_left := by decide +kernel

private def box27689_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram4_left 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27689_3_gram5_right : Option (Grid 12) := box27689_3_gram5_rightRows.map Grid.ofRows
private theorem box27689_3_gram5_right_eq : splitChild? row27689Orientation.signs box27689_3_gram4_left 0 0 1 7 (-63937605559043) true = box27689_3_gram5_right := by decide +kernel

private theorem box27689_3_gram6_run : box27689_3_gram5_left.bind (run row27689Orientation.signs 0 0x0) = box27689_3_gram5_left :=
  run_from_zero row27689Orientation.signs 0 box27689_3_gram5_left

private def box27689_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram5_left 0 0 3 7 (67434296973385) false).map Grid.toRows)
private def box27689_3_gram6_left : Option (Grid 12) := box27689_3_gram6_leftRows.map Grid.ofRows
private theorem box27689_3_gram6_left_eq : splitChild? row27689Orientation.signs box27689_3_gram5_left 0 0 3 7 (67434296973385) false = box27689_3_gram6_left := by decide +kernel

private def box27689_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram5_left 0 0 3 7 (67434296973385) true).map Grid.toRows)
private def box27689_3_gram6_right : Option (Grid 12) := box27689_3_gram6_rightRows.map Grid.ofRows
private theorem box27689_3_gram6_right_eq : splitChild? row27689Orientation.signs box27689_3_gram5_left 0 0 3 7 (67434296973385) true = box27689_3_gram6_right := by decide +kernel

private def box27689_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3))).map Grid.toRows)
private def box27689_3_gram7_run0 : Option (Grid 12) := box27689_3_gram7_run0Rows.map Grid.ofRows
private theorem box27689_3_gram7_run0_eq : (box27689_3_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3)) = box27689_3_gram7_run0 := by decide +kernel

private theorem box27689_3_gram7_run : box27689_3_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3) = box27689_3_gram7_run0 :=
  box27689_3_gram7_run0_eq

private def box27689_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram7_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27689_3_gram7_left : Option (Grid 12) := box27689_3_gram7_leftRows.map Grid.ofRows
private theorem box27689_3_gram7_left_eq : splitChild? row27689Orientation.signs box27689_3_gram7_run0 0 0 1 7 (-87492275760244) false = box27689_3_gram7_left := by decide +kernel

private def box27689_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram7_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27689_3_gram7_right : Option (Grid 12) := box27689_3_gram7_rightRows.map Grid.ofRows
private theorem box27689_3_gram7_right_eq : splitChild? row27689Orientation.signs box27689_3_gram7_run0 0 0 1 7 (-87492275760244) true = box27689_3_gram7_right := by decide +kernel

private def box27689_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram7_left.bind (run row27689Orientation.signs 1 0xb187))).map Grid.toRows)
private def box27689_3_gram8_run0 : Option (Grid 12) := box27689_3_gram8_run0Rows.map Grid.ofRows
private theorem box27689_3_gram8_run0_eq : (box27689_3_gram7_left.bind (run row27689Orientation.signs 1 0xb187)) = box27689_3_gram8_run0 := by decide +kernel

private theorem box27689_3_gram8_run : box27689_3_gram7_left.bind (run row27689Orientation.signs 1 0xb187) = box27689_3_gram8_run0 :=
  box27689_3_gram8_run0_eq

private def box27689_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram8_run0 0 0 3 7 (44462408674575) false).map Grid.toRows)
private def box27689_3_gram8_left : Option (Grid 12) := box27689_3_gram8_leftRows.map Grid.ofRows
private theorem box27689_3_gram8_left_eq : splitChild? row27689Orientation.signs box27689_3_gram8_run0 0 0 3 7 (44462408674575) false = box27689_3_gram8_left := by decide +kernel

private def box27689_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram8_run0 0 0 3 7 (44462408674575) true).map Grid.toRows)
private def box27689_3_gram8_right : Option (Grid 12) := box27689_3_gram8_rightRows.map Grid.ofRows
private theorem box27689_3_gram8_right_eq : splitChild? row27689Orientation.signs box27689_3_gram8_run0 0 0 3 7 (44462408674575) true = box27689_3_gram8_right := by decide +kernel

private def box27689_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram8_left.bind (run row27689Orientation.signs 14 0xb394b471b490b174b493b08380739043403143b9b387b49343717031))).map Grid.toRows)
private def box27689_3_gram9_run0 : Option (Grid 12) := box27689_3_gram9_run0Rows.map Grid.ofRows
private theorem box27689_3_gram9_run0_eq : (box27689_3_gram8_left.bind (run row27689Orientation.signs 14 0xb394b471b490b174b493b08380739043403143b9b387b49343717031)) = box27689_3_gram9_run0 := by decide +kernel

private theorem box27689_3_gram9_run : box27689_3_gram8_left.bind (run row27689Orientation.signs 14 0xb394b471b490b174b493b08380739043403143b9b387b49343717031) = box27689_3_gram9_run0 :=
  box27689_3_gram9_run0_eq

def box27689_3_gram9 : Tree 12 := .close 14 0xb394b471b490b174b493b08380739043403143b9b387b49343717031
private theorem box27689_3_gram9_checked : box27689_3_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram9_run (by decide +kernel)

private def box27689_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram8_right.bind (run row27689Orientation.signs 30 0x52b6b573b273b3973270974070545431403143b9b475b375437575a352735471537175a3b5735371543175a343a7a387a45354715371437175317031))).map Grid.toRows)
private def box27689_3_gram10_run0 : Option (Grid 12) := box27689_3_gram10_run0Rows.map Grid.ofRows
private theorem box27689_3_gram10_run0_eq : (box27689_3_gram8_right.bind (run row27689Orientation.signs 30 0x52b6b573b273b3973270974070545431403143b9b475b375437575a352735471537175a3b5735371543175a343a7a387a45354715371437175317031)) = box27689_3_gram10_run0 := by decide +kernel

private theorem box27689_3_gram10_run : box27689_3_gram8_right.bind (run row27689Orientation.signs 30 0x52b6b573b273b3973270974070545431403143b9b475b375437575a352735471537175a3b5735371543175a343a7a387a45354715371437175317031) = box27689_3_gram10_run0 :=
  box27689_3_gram10_run0_eq

def box27689_3_gram10 : Tree 12 := .close 30 0x52b6b573b273b3973270974070545431403143b9b475b375437575a352735471537175a3b5735371543175a343a7a387a45354715371437175317031
private theorem box27689_3_gram10_checked : box27689_3_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram10_run (by decide +kernel)

def box27689_3_gram8 : Tree 12 := .split 1 0xb187 3 7 (44462408674575) box27689_3_gram9 box27689_3_gram10
private theorem box27689_3_gram8_checked : box27689_3_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram8_run box27689_3_gram8_left_eq box27689_3_gram8_right_eq box27689_3_gram9_checked box27689_3_gram10_checked

private theorem box27689_3_gram11_run : box27689_3_gram7_right.bind (run row27689Orientation.signs 0 0x0) = box27689_3_gram7_right :=
  run_from_zero row27689Orientation.signs 0 box27689_3_gram7_right

private def box27689_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram7_right 0 0 3 7 (44462408674575) false).map Grid.toRows)
private def box27689_3_gram11_left : Option (Grid 12) := box27689_3_gram11_leftRows.map Grid.ofRows
private theorem box27689_3_gram11_left_eq : splitChild? row27689Orientation.signs box27689_3_gram7_right 0 0 3 7 (44462408674575) false = box27689_3_gram11_left := by decide +kernel

private def box27689_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram7_right 0 0 3 7 (44462408674575) true).map Grid.toRows)
private def box27689_3_gram11_right : Option (Grid 12) := box27689_3_gram11_rightRows.map Grid.ofRows
private theorem box27689_3_gram11_right_eq : splitChild? row27689Orientation.signs box27689_3_gram7_right 0 0 3 7 (44462408674575) true = box27689_3_gram11_right := by decide +kernel

private def box27689_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram11_left.bind (run row27689Orientation.signs 28 0xb562b571b24042b752b6b175b265b574b174b07452737031b490327052b6b083b5738073904354717341403143b9b38775a3b49343717031))).map Grid.toRows)
private def box27689_3_gram12_run0 : Option (Grid 12) := box27689_3_gram12_run0Rows.map Grid.ofRows
private theorem box27689_3_gram12_run0_eq : (box27689_3_gram11_left.bind (run row27689Orientation.signs 28 0xb562b571b24042b752b6b175b265b574b174b07452737031b490327052b6b083b5738073904354717341403143b9b38775a3b49343717031)) = box27689_3_gram12_run0 := by decide +kernel

private theorem box27689_3_gram12_run : box27689_3_gram11_left.bind (run row27689Orientation.signs 28 0xb562b571b24042b752b6b175b265b574b174b07452737031b490327052b6b083b5738073904354717341403143b9b38775a3b49343717031) = box27689_3_gram12_run0 :=
  box27689_3_gram12_run0_eq

def box27689_3_gram12 : Tree 12 := .close 28 0xb562b571b24042b752b6b175b265b574b174b07452737031b490327052b6b083b5738073904354717341403143b9b38775a3b49343717031
private theorem box27689_3_gram12_checked : box27689_3_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram12_run (by decide +kernel)

private def box27689_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram11_right.bind (run row27689Orientation.signs 3 0x75a3b573a387))).map Grid.toRows)
private def box27689_3_gram13_run0 : Option (Grid 12) := box27689_3_gram13_run0Rows.map Grid.ofRows
private theorem box27689_3_gram13_run0_eq : (box27689_3_gram11_right.bind (run row27689Orientation.signs 3 0x75a3b573a387)) = box27689_3_gram13_run0 := by decide +kernel

private theorem box27689_3_gram13_run : box27689_3_gram11_right.bind (run row27689Orientation.signs 3 0x75a3b573a387) = box27689_3_gram13_run0 :=
  box27689_3_gram13_run0_eq

private def box27689_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram13_run0 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27689_3_gram13_left : Option (Grid 12) := box27689_3_gram13_leftRows.map Grid.ofRows
private theorem box27689_3_gram13_left_eq : splitChild? row27689Orientation.signs box27689_3_gram13_run0 0 0 1 7 (-75714940659644) false = box27689_3_gram13_left := by decide +kernel

private def box27689_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram13_run0 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27689_3_gram13_right : Option (Grid 12) := box27689_3_gram13_rightRows.map Grid.ofRows
private theorem box27689_3_gram13_right_eq : splitChild? row27689Orientation.signs box27689_3_gram13_run0 0 0 1 7 (-75714940659644) true = box27689_3_gram13_right := by decide +kernel

private def box27689_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram13_left.bind (run row27689Orientation.signs 32 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265b174b072b571b49052b6b265b1745273b072b571b490327052b6b265b174b072b571b490b175b265b1745273b07270515031b49052b6b26575a3b2735273b073b072327052b6b265b083b573b273527380735371705150314031327043a752b6b475b37575a3b573a471537170515031a187b37575a381735073537143717031))).map Grid.toRows)
private def box27689_3_gram14_run0 : Option (Grid 12) := box27689_3_gram14_run0Rows.map Grid.ofRows
private theorem box27689_3_gram14_run0_eq : (box27689_3_gram13_left.bind (run row27689Orientation.signs 32 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265b174b072b571b49052b6b265b1745273b072b571b490327052b6b265b174b072b571b490b175b265b1745273b07270515031b49052b6b26575a3b2735273b073b072327052b6b265b083b573b273527380735371705150314031327043a752b6b475b37575a3b573a471537170515031a187b37575a381735073537143717031)) = box27689_3_gram14_run0 := by decide +kernel

private def box27689_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram14_run0.bind (run row27689Orientation.signs 32 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265b174b072b571b49052b6b265b1745273b072b571b490327052b6b265b174b072b571b490b175b265b1745273b07270515031b49052b6b26575a3b2735273b073))).map Grid.toRows)
private def box27689_3_gram14_run32 : Option (Grid 12) := box27689_3_gram14_run32Rows.map Grid.ofRows
private theorem box27689_3_gram14_run32_eq : (box27689_3_gram14_run0.bind (run row27689Orientation.signs 32 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265b174b072b571b49052b6b265b1745273b072b571b490327052b6b265b174b072b571b490b175b265b1745273b07270515031b49052b6b26575a3b2735273b073)) = box27689_3_gram14_run32 := by decide +kernel

private def box27689_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram14_run32.bind (run row27689Orientation.signs 17 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265))).map Grid.toRows)
private def box27689_3_gram14_run64 : Option (Grid 12) := box27689_3_gram14_run64Rows.map Grid.ofRows
private theorem box27689_3_gram14_run64_eq : (box27689_3_gram14_run32.bind (run row27689Orientation.signs 17 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265)) = box27689_3_gram14_run64 := by decide +kernel

private theorem box27689_3_gram14_run : box27689_3_gram13_left.bind (run row27689Orientation.signs 81 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265b174b072b571b49052b6b265b1745273b072b571b490327052b6b265b174b072b571b490b175b265b1745273b07270515031b49052b6b26575a3b2735273b073b072327052b6b265b083b573b273527380735371705150314031327043a752b6b475b37575a3b573a471537170515031a187b37575a381735073537143717031) = box27689_3_gram14_run64 :=
  run_from_eq row27689Orientation.signs 32 49 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265b174b072b571b49052b6b265b1745273b072b571b490327052b6b265b174b072b571b490b175b265b1745273b07270515031b49052b6b26575a3b2735273b073b072327052b6b265b083b573b273527380735371705150314031327043a752b6b475b37575a3b573a471537170515031a187b37575a381735073537143717031 box27689_3_gram14_run0_eq (run_from_eq row27689Orientation.signs 32 17 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265b174b072b571b49052b6b265b1745273b072b571b490327052b6b265b174b072b571b490b175b265b1745273b07270515031b49052b6b26575a3b2735273b073 box27689_3_gram14_run32_eq (box27689_3_gram14_run64_eq))

def box27689_3_gram14 : Tree 12 := .close 81 0x52b6b273b571b375b175b394b174b781b571b471b490b175b174b072b571b490b265b174b072b571b49052b6b265b1745273b072b571b490327052b6b265b174b072b571b490b175b265b1745273b07270515031b49052b6b26575a3b2735273b073b072327052b6b265b083b573b273527380735371705150314031327043a752b6b475b37575a3b573a471537170515031a187b37575a381735073537143717031
private theorem box27689_3_gram14_checked : box27689_3_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram14_run (by decide +kernel)

private def box27689_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram13_right.bind (run row27689Orientation.signs 32 0x52b6b265b574b2735273b5625471b490b375b26575a3b0835273b072537152b6b265b573b27352b6b37575a3b573b2735273537140313270b375807343717031))).map Grid.toRows)
private def box27689_3_gram15_run0 : Option (Grid 12) := box27689_3_gram15_run0Rows.map Grid.ofRows
private theorem box27689_3_gram15_run0_eq : (box27689_3_gram13_right.bind (run row27689Orientation.signs 32 0x52b6b265b574b2735273b5625471b490b375b26575a3b0835273b072537152b6b265b573b27352b6b37575a3b573b2735273537140313270b375807343717031)) = box27689_3_gram15_run0 := by decide +kernel

private theorem box27689_3_gram15_run : box27689_3_gram13_right.bind (run row27689Orientation.signs 32 0x52b6b265b574b2735273b5625471b490b375b26575a3b0835273b072537152b6b265b573b27352b6b37575a3b573b2735273537140313270b375807343717031) = box27689_3_gram15_run0 :=
  box27689_3_gram15_run0_eq

def box27689_3_gram15 : Tree 12 := .close 32 0x52b6b265b574b2735273b5625471b490b375b26575a3b0835273b072537152b6b265b573b27352b6b37575a3b573b2735273537140313270b375807343717031
private theorem box27689_3_gram15_checked : box27689_3_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram15_run (by decide +kernel)

def box27689_3_gram13 : Tree 12 := .split 3 0x75a3b573a387 1 7 (-75714940659644) box27689_3_gram14 box27689_3_gram15
private theorem box27689_3_gram13_checked : box27689_3_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram13_run box27689_3_gram13_left_eq box27689_3_gram13_right_eq box27689_3_gram14_checked box27689_3_gram15_checked

def box27689_3_gram11 : Tree 12 := .split 0 0x0 3 7 (44462408674575) box27689_3_gram12 box27689_3_gram13
private theorem box27689_3_gram11_checked : box27689_3_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram11_run box27689_3_gram11_left_eq box27689_3_gram11_right_eq box27689_3_gram12_checked box27689_3_gram13_checked

def box27689_3_gram7 : Tree 12 := .split 4 0x43755471b38775a3 1 7 (-87492275760244) box27689_3_gram8 box27689_3_gram11
private theorem box27689_3_gram7_checked : box27689_3_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram7_run box27689_3_gram7_left_eq box27689_3_gram7_right_eq box27689_3_gram8_checked box27689_3_gram11_checked

private def box27689_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram6_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_3_gram16_run0 : Option (Grid 12) := box27689_3_gram16_run0Rows.map Grid.ofRows
private theorem box27689_3_gram16_run0_eq : (box27689_3_gram6_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_3_gram16_run0 := by decide +kernel

private theorem box27689_3_gram16_run : box27689_3_gram6_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_3_gram16_run0 :=
  box27689_3_gram16_run0_eq

private def box27689_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram16_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27689_3_gram16_left : Option (Grid 12) := box27689_3_gram16_leftRows.map Grid.ofRows
private theorem box27689_3_gram16_left_eq : splitChild? row27689Orientation.signs box27689_3_gram16_run0 0 0 1 7 (-87492275760244) false = box27689_3_gram16_left := by decide +kernel

private def box27689_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram16_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27689_3_gram16_right : Option (Grid 12) := box27689_3_gram16_rightRows.map Grid.ofRows
private theorem box27689_3_gram16_right_eq : splitChild? row27689Orientation.signs box27689_3_gram16_run0 0 0 1 7 (-87492275760244) true = box27689_3_gram16_right := by decide +kernel

private def box27689_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram16_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531))).map Grid.toRows)
private def box27689_3_gram17_run0 : Option (Grid 12) := box27689_3_gram17_run0Rows.map Grid.ofRows
private theorem box27689_3_gram17_run0_eq : (box27689_3_gram16_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531)) = box27689_3_gram17_run0 := by decide +kernel

private theorem box27689_3_gram17_run : box27689_3_gram16_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531) = box27689_3_gram17_run0 :=
  box27689_3_gram17_run0_eq

def box27689_3_gram17 : Tree 12 := .close 5 0xa37575a375a885a77531
private theorem box27689_3_gram17_checked : box27689_3_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram17_run (by decide +kernel)

private def box27689_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram16_right.bind (run row27689Orientation.signs 7 0x954150735471705175a375a1a187))).map Grid.toRows)
private def box27689_3_gram18_run0 : Option (Grid 12) := box27689_3_gram18_run0Rows.map Grid.ofRows
private theorem box27689_3_gram18_run0_eq : (box27689_3_gram16_right.bind (run row27689Orientation.signs 7 0x954150735471705175a375a1a187)) = box27689_3_gram18_run0 := by decide +kernel

private theorem box27689_3_gram18_run : box27689_3_gram16_right.bind (run row27689Orientation.signs 7 0x954150735471705175a375a1a187) = box27689_3_gram18_run0 :=
  box27689_3_gram18_run0_eq

private def box27689_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram18_run0 0 0 3 7 (90406185272195) false).map Grid.toRows)
private def box27689_3_gram18_left : Option (Grid 12) := box27689_3_gram18_leftRows.map Grid.ofRows
private theorem box27689_3_gram18_left_eq : splitChild? row27689Orientation.signs box27689_3_gram18_run0 0 0 3 7 (90406185272195) false = box27689_3_gram18_left := by decide +kernel

private def box27689_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram18_run0 0 0 3 7 (90406185272195) true).map Grid.toRows)
private def box27689_3_gram18_right : Option (Grid 12) := box27689_3_gram18_rightRows.map Grid.ofRows
private theorem box27689_3_gram18_right_eq : splitChild? row27689Orientation.signs box27689_3_gram18_run0 0 0 3 7 (90406185272195) true = box27689_3_gram18_right := by decide +kernel

private def box27689_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram18_left.bind (run row27689Orientation.signs 9 0x75a353714351503175a3b573537175a3a387))).map Grid.toRows)
private def box27689_3_gram19_run0 : Option (Grid 12) := box27689_3_gram19_run0Rows.map Grid.ofRows
private theorem box27689_3_gram19_run0_eq : (box27689_3_gram18_left.bind (run row27689Orientation.signs 9 0x75a353714351503175a3b573537175a3a387)) = box27689_3_gram19_run0 := by decide +kernel

private theorem box27689_3_gram19_run : box27689_3_gram18_left.bind (run row27689Orientation.signs 9 0x75a353714351503175a3b573537175a3a387) = box27689_3_gram19_run0 :=
  box27689_3_gram19_run0_eq

private def box27689_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram19_run0 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27689_3_gram19_left : Option (Grid 12) := box27689_3_gram19_leftRows.map Grid.ofRows
private theorem box27689_3_gram19_left_eq : splitChild? row27689Orientation.signs box27689_3_gram19_run0 0 0 1 7 (-75714940659644) false = box27689_3_gram19_left := by decide +kernel

private def box27689_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram19_run0 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27689_3_gram19_right : Option (Grid 12) := box27689_3_gram19_rightRows.map Grid.ofRows
private theorem box27689_3_gram19_right_eq : splitChild? row27689Orientation.signs box27689_3_gram19_run0 0 0 1 7 (-75714940659644) true = box27689_3_gram19_right := by decide +kernel

private def box27689_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram19_left.bind (run row27689Orientation.signs 2 0x73a57531))).map Grid.toRows)
private def box27689_3_gram20_run0 : Option (Grid 12) := box27689_3_gram20_run0Rows.map Grid.ofRows
private theorem box27689_3_gram20_run0_eq : (box27689_3_gram19_left.bind (run row27689Orientation.signs 2 0x73a57531)) = box27689_3_gram20_run0 := by decide +kernel

private theorem box27689_3_gram20_run : box27689_3_gram19_left.bind (run row27689Orientation.signs 2 0x73a57531) = box27689_3_gram20_run0 :=
  box27689_3_gram20_run0_eq

def box27689_3_gram20 : Tree 12 := .close 2 0x73a57531
private theorem box27689_3_gram20_checked : box27689_3_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram20_run (by decide +kernel)

private def box27689_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram19_right.bind (run row27689Orientation.signs 32 0x85b995b6b576967575a3967153717621215098409740954084a752b66175b5738573b2735273807350314031327061a5a675a475b37575a3a153914354715371437170517031))).map Grid.toRows)
private def box27689_3_gram21_run0 : Option (Grid 12) := box27689_3_gram21_run0Rows.map Grid.ofRows
private theorem box27689_3_gram21_run0_eq : (box27689_3_gram19_right.bind (run row27689Orientation.signs 32 0x85b995b6b576967575a3967153717621215098409740954084a752b66175b5738573b2735273807350314031327061a5a675a475b37575a3a153914354715371437170517031)) = box27689_3_gram21_run0 := by decide +kernel

private def box27689_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram21_run0.bind (run row27689Orientation.signs 3 0x85b995b6b576))).map Grid.toRows)
private def box27689_3_gram21_run32 : Option (Grid 12) := box27689_3_gram21_run32Rows.map Grid.ofRows
private theorem box27689_3_gram21_run32_eq : (box27689_3_gram21_run0.bind (run row27689Orientation.signs 3 0x85b995b6b576)) = box27689_3_gram21_run32 := by decide +kernel

private theorem box27689_3_gram21_run : box27689_3_gram19_right.bind (run row27689Orientation.signs 35 0x85b995b6b576967575a3967153717621215098409740954084a752b66175b5738573b2735273807350314031327061a5a675a475b37575a3a153914354715371437170517031) = box27689_3_gram21_run32 :=
  run_from_eq row27689Orientation.signs 32 3 0x85b995b6b576967575a3967153717621215098409740954084a752b66175b5738573b2735273807350314031327061a5a675a475b37575a3a153914354715371437170517031 box27689_3_gram21_run0_eq (box27689_3_gram21_run32_eq)

def box27689_3_gram21 : Tree 12 := .close 35 0x85b995b6b576967575a3967153717621215098409740954084a752b66175b5738573b2735273807350314031327061a5a675a475b37575a3a153914354715371437170517031
private theorem box27689_3_gram21_checked : box27689_3_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram21_run (by decide +kernel)

def box27689_3_gram19 : Tree 12 := .split 9 0x75a353714351503175a3b573537175a3a387 1 7 (-75714940659644) box27689_3_gram20 box27689_3_gram21
private theorem box27689_3_gram19_checked : box27689_3_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram19_run box27689_3_gram19_left_eq box27689_3_gram19_right_eq box27689_3_gram20_checked box27689_3_gram21_checked

private def box27689_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram18_right.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_3_gram22_run0 : Option (Grid 12) := box27689_3_gram22_run0Rows.map Grid.ofRows
private theorem box27689_3_gram22_run0_eq : (box27689_3_gram18_right.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_3_gram22_run0 := by decide +kernel

private theorem box27689_3_gram22_run : box27689_3_gram18_right.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_3_gram22_run0 :=
  box27689_3_gram22_run0_eq

def box27689_3_gram22 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_3_gram22_checked : box27689_3_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram22_run (by decide +kernel)

def box27689_3_gram18 : Tree 12 := .split 7 0x954150735471705175a375a1a187 3 7 (90406185272195) box27689_3_gram19 box27689_3_gram22
private theorem box27689_3_gram18_checked : box27689_3_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram18_run box27689_3_gram18_left_eq box27689_3_gram18_right_eq box27689_3_gram19_checked box27689_3_gram22_checked

def box27689_3_gram16 : Tree 12 := .split 1 0xa387 1 7 (-87492275760244) box27689_3_gram17 box27689_3_gram18
private theorem box27689_3_gram16_checked : box27689_3_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram16_run box27689_3_gram16_left_eq box27689_3_gram16_right_eq box27689_3_gram17_checked box27689_3_gram18_checked

def box27689_3_gram6 : Tree 12 := .split 0 0x0 3 7 (67434296973385) box27689_3_gram7 box27689_3_gram16
private theorem box27689_3_gram6_checked : box27689_3_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram6_run box27689_3_gram6_left_eq box27689_3_gram6_right_eq box27689_3_gram7_checked box27689_3_gram16_checked

private theorem box27689_3_gram23_run : box27689_3_gram5_right.bind (run row27689Orientation.signs 0 0x0) = box27689_3_gram5_right :=
  run_from_zero row27689Orientation.signs 0 box27689_3_gram5_right

private def box27689_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram5_right 0 0 3 7 (67434296973385) false).map Grid.toRows)
private def box27689_3_gram23_left : Option (Grid 12) := box27689_3_gram23_leftRows.map Grid.ofRows
private theorem box27689_3_gram23_left_eq : splitChild? row27689Orientation.signs box27689_3_gram5_right 0 0 3 7 (67434296973385) false = box27689_3_gram23_left := by decide +kernel

private def box27689_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram5_right 0 0 3 7 (67434296973385) true).map Grid.toRows)
private def box27689_3_gram23_right : Option (Grid 12) := box27689_3_gram23_rightRows.map Grid.ofRows
private theorem box27689_3_gram23_right_eq : splitChild? row27689Orientation.signs box27689_3_gram5_right 0 0 3 7 (67434296973385) true = box27689_3_gram23_right := by decide +kernel

private def box27689_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram23_left.bind (run row27689Orientation.signs 2 0x75a37031))).map Grid.toRows)
private def box27689_3_gram24_run0 : Option (Grid 12) := box27689_3_gram24_run0Rows.map Grid.ofRows
private theorem box27689_3_gram24_run0_eq : (box27689_3_gram23_left.bind (run row27689Orientation.signs 2 0x75a37031)) = box27689_3_gram24_run0 := by decide +kernel

private theorem box27689_3_gram24_run : box27689_3_gram23_left.bind (run row27689Orientation.signs 2 0x75a37031) = box27689_3_gram24_run0 :=
  box27689_3_gram24_run0_eq

private def box27689_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram24_run0 0 0 1 7 (-40382935357843) false).map Grid.toRows)
private def box27689_3_gram24_left : Option (Grid 12) := box27689_3_gram24_leftRows.map Grid.ofRows
private theorem box27689_3_gram24_left_eq : splitChild? row27689Orientation.signs box27689_3_gram24_run0 0 0 1 7 (-40382935357843) false = box27689_3_gram24_left := by decide +kernel

private def box27689_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram24_run0 0 0 1 7 (-40382935357843) true).map Grid.toRows)
private def box27689_3_gram24_right : Option (Grid 12) := box27689_3_gram24_rightRows.map Grid.ofRows
private theorem box27689_3_gram24_right_eq : splitChild? row27689Orientation.signs box27689_3_gram24_run0 0 0 1 7 (-40382935357843) true = box27689_3_gram24_right := by decide +kernel

private def box27689_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram24_left.bind (run row27689Orientation.signs 3 0xa4717051a187))).map Grid.toRows)
private def box27689_3_gram25_run0 : Option (Grid 12) := box27689_3_gram25_run0Rows.map Grid.ofRows
private theorem box27689_3_gram25_run0_eq : (box27689_3_gram24_left.bind (run row27689Orientation.signs 3 0xa4717051a187)) = box27689_3_gram25_run0 := by decide +kernel

private theorem box27689_3_gram25_run : box27689_3_gram24_left.bind (run row27689Orientation.signs 3 0xa4717051a187) = box27689_3_gram25_run0 :=
  box27689_3_gram25_run0_eq

private def box27689_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram25_run0 0 0 3 7 (44462408674575) false).map Grid.toRows)
private def box27689_3_gram25_left : Option (Grid 12) := box27689_3_gram25_leftRows.map Grid.ofRows
private theorem box27689_3_gram25_left_eq : splitChild? row27689Orientation.signs box27689_3_gram25_run0 0 0 3 7 (44462408674575) false = box27689_3_gram25_left := by decide +kernel

private def box27689_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram25_run0 0 0 3 7 (44462408674575) true).map Grid.toRows)
private def box27689_3_gram25_right : Option (Grid 12) := box27689_3_gram25_rightRows.map Grid.ofRows
private theorem box27689_3_gram25_right_eq : splitChild? row27689Orientation.signs box27689_3_gram25_run0 0 0 3 7 (44462408674575) true = box27689_3_gram25_right := by decide +kernel

private def box27689_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram25_left.bind (run row27689Orientation.signs 13 0x52b6b573b2735273321075a32173537121303210b38721733270))).map Grid.toRows)
private def box27689_3_gram26_run0 : Option (Grid 12) := box27689_3_gram26_run0Rows.map Grid.ofRows
private theorem box27689_3_gram26_run0_eq : (box27689_3_gram25_left.bind (run row27689Orientation.signs 13 0x52b6b573b2735273321075a32173537121303210b38721733270)) = box27689_3_gram26_run0 := by decide +kernel

private theorem box27689_3_gram26_run : box27689_3_gram25_left.bind (run row27689Orientation.signs 13 0x52b6b573b2735273321075a32173537121303210b38721733270) = box27689_3_gram26_run0 :=
  box27689_3_gram26_run0_eq

def box27689_3_gram26 : Tree 12 := .close 13 0x52b6b573b2735273321075a32173537121303210b38721733270
private theorem box27689_3_gram26_checked : box27689_3_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram26_run (by decide +kernel)

private def box27689_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram25_right.bind (run row27689Orientation.signs 21 0xb072b2655273327052b675a3b083b5735371705150415031b37575a354715371403143a7a38780737031))).map Grid.toRows)
private def box27689_3_gram27_run0 : Option (Grid 12) := box27689_3_gram27_run0Rows.map Grid.ofRows
private theorem box27689_3_gram27_run0_eq : (box27689_3_gram25_right.bind (run row27689Orientation.signs 21 0xb072b2655273327052b675a3b083b5735371705150415031b37575a354715371403143a7a38780737031)) = box27689_3_gram27_run0 := by decide +kernel

private theorem box27689_3_gram27_run : box27689_3_gram25_right.bind (run row27689Orientation.signs 21 0xb072b2655273327052b675a3b083b5735371705150415031b37575a354715371403143a7a38780737031) = box27689_3_gram27_run0 :=
  box27689_3_gram27_run0_eq

private def box27689_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram27_run0 0 0 1 7 (-52160270458443) false).map Grid.toRows)
private def box27689_3_gram27_left : Option (Grid 12) := box27689_3_gram27_leftRows.map Grid.ofRows
private theorem box27689_3_gram27_left_eq : splitChild? row27689Orientation.signs box27689_3_gram27_run0 0 0 1 7 (-52160270458443) false = box27689_3_gram27_left := by decide +kernel

private def box27689_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram27_run0 0 0 1 7 (-52160270458443) true).map Grid.toRows)
private def box27689_3_gram27_right : Option (Grid 12) := box27689_3_gram27_rightRows.map Grid.ofRows
private theorem box27689_3_gram27_right_eq : splitChild? row27689Orientation.signs box27689_3_gram27_run0 0 0 1 7 (-52160270458443) true = box27689_3_gram27_right := by decide +kernel

private def box27689_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram27_left.bind (run row27689Orientation.signs 13 0x52b6b2735273b5713270b375b175b17475a3537170517031b490))).map Grid.toRows)
private def box27689_3_gram28_run0 : Option (Grid 12) := box27689_3_gram28_run0Rows.map Grid.ofRows
private theorem box27689_3_gram28_run0_eq : (box27689_3_gram27_left.bind (run row27689Orientation.signs 13 0x52b6b2735273b5713270b375b175b17475a3537170517031b490)) = box27689_3_gram28_run0 := by decide +kernel

private theorem box27689_3_gram28_run : box27689_3_gram27_left.bind (run row27689Orientation.signs 13 0x52b6b2735273b5713270b375b175b17475a3537170517031b490) = box27689_3_gram28_run0 :=
  box27689_3_gram28_run0_eq

def box27689_3_gram28 : Tree 12 := .close 13 0x52b6b2735273b5713270b375b175b17475a3537170517031b490
private theorem box27689_3_gram28_checked : box27689_3_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram28_run (by decide +kernel)

private def box27689_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram27_right.bind (run row27689Orientation.signs 7 0x52b6b573b2735273537132707031))).map Grid.toRows)
private def box27689_3_gram29_run0 : Option (Grid 12) := box27689_3_gram29_run0Rows.map Grid.ofRows
private theorem box27689_3_gram29_run0_eq : (box27689_3_gram27_right.bind (run row27689Orientation.signs 7 0x52b6b573b2735273537132707031)) = box27689_3_gram29_run0 := by decide +kernel

private theorem box27689_3_gram29_run : box27689_3_gram27_right.bind (run row27689Orientation.signs 7 0x52b6b573b2735273537132707031) = box27689_3_gram29_run0 :=
  box27689_3_gram29_run0_eq

def box27689_3_gram29 : Tree 12 := .close 7 0x52b6b573b2735273537132707031
private theorem box27689_3_gram29_checked : box27689_3_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram29_run (by decide +kernel)

def box27689_3_gram27 : Tree 12 := .split 21 0xb072b2655273327052b675a3b083b5735371705150415031b37575a354715371403143a7a38780737031 1 7 (-52160270458443) box27689_3_gram28 box27689_3_gram29
private theorem box27689_3_gram27_checked : box27689_3_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram27_run box27689_3_gram27_left_eq box27689_3_gram27_right_eq box27689_3_gram28_checked box27689_3_gram29_checked

def box27689_3_gram25 : Tree 12 := .split 3 0xa4717051a187 3 7 (44462408674575) box27689_3_gram26 box27689_3_gram27
private theorem box27689_3_gram25_checked : box27689_3_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram25_run box27689_3_gram25_left_eq box27689_3_gram25_right_eq box27689_3_gram26_checked box27689_3_gram27_checked

private def box27689_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram24_right.bind (run row27689Orientation.signs 18 0x52b65273b571b27121303210b17575a3b1732173537121303210b375b175b57321733270))).map Grid.toRows)
private def box27689_3_gram30_run0 : Option (Grid 12) := box27689_3_gram30_run0Rows.map Grid.ofRows
private theorem box27689_3_gram30_run0_eq : (box27689_3_gram24_right.bind (run row27689Orientation.signs 18 0x52b65273b571b27121303210b17575a3b1732173537121303210b375b175b57321733270)) = box27689_3_gram30_run0 := by decide +kernel

private theorem box27689_3_gram30_run : box27689_3_gram24_right.bind (run row27689Orientation.signs 18 0x52b65273b571b27121303210b17575a3b1732173537121303210b375b175b57321733270) = box27689_3_gram30_run0 :=
  box27689_3_gram30_run0_eq

def box27689_3_gram30 : Tree 12 := .close 18 0x52b65273b571b27121303210b17575a3b1732173537121303210b375b175b57321733270
private theorem box27689_3_gram30_checked : box27689_3_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram30_run (by decide +kernel)

def box27689_3_gram24 : Tree 12 := .split 2 0x75a37031 1 7 (-40382935357843) box27689_3_gram25 box27689_3_gram30
private theorem box27689_3_gram24_checked : box27689_3_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram24_run box27689_3_gram24_left_eq box27689_3_gram24_right_eq box27689_3_gram25_checked box27689_3_gram30_checked

private def box27689_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram23_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_3_gram31_run0 : Option (Grid 12) := box27689_3_gram31_run0Rows.map Grid.ofRows
private theorem box27689_3_gram31_run0_eq : (box27689_3_gram23_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_3_gram31_run0 := by decide +kernel

private theorem box27689_3_gram31_run : box27689_3_gram23_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_3_gram31_run0 :=
  box27689_3_gram31_run0_eq

private def box27689_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram31_run0 0 0 1 7 (-40382935357843) false).map Grid.toRows)
private def box27689_3_gram31_left : Option (Grid 12) := box27689_3_gram31_leftRows.map Grid.ofRows
private theorem box27689_3_gram31_left_eq : splitChild? row27689Orientation.signs box27689_3_gram31_run0 0 0 1 7 (-40382935357843) false = box27689_3_gram31_left := by decide +kernel

private def box27689_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram31_run0 0 0 1 7 (-40382935357843) true).map Grid.toRows)
private def box27689_3_gram31_right : Option (Grid 12) := box27689_3_gram31_rightRows.map Grid.ofRows
private theorem box27689_3_gram31_right_eq : splitChild? row27689Orientation.signs box27689_3_gram31_run0 0 0 1 7 (-40382935357843) true = box27689_3_gram31_right := by decide +kernel

private def box27689_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram31_left.bind (run row27689Orientation.signs 7 0xa97475a375a1a471a18786718271))).map Grid.toRows)
private def box27689_3_gram32_run0 : Option (Grid 12) := box27689_3_gram32_run0Rows.map Grid.ofRows
private theorem box27689_3_gram32_run0_eq : (box27689_3_gram31_left.bind (run row27689Orientation.signs 7 0xa97475a375a1a471a18786718271)) = box27689_3_gram32_run0 := by decide +kernel

private theorem box27689_3_gram32_run : box27689_3_gram31_left.bind (run row27689Orientation.signs 7 0xa97475a375a1a471a18786718271) = box27689_3_gram32_run0 :=
  box27689_3_gram32_run0_eq

private def box27689_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram32_run0 0 0 3 7 (90406185272195) false).map Grid.toRows)
private def box27689_3_gram32_left : Option (Grid 12) := box27689_3_gram32_leftRows.map Grid.ofRows
private theorem box27689_3_gram32_left_eq : splitChild? row27689Orientation.signs box27689_3_gram32_run0 0 0 3 7 (90406185272195) false = box27689_3_gram32_left := by decide +kernel

private def box27689_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram32_run0 0 0 3 7 (90406185272195) true).map Grid.toRows)
private def box27689_3_gram32_right : Option (Grid 12) := box27689_3_gram32_rightRows.map Grid.ofRows
private theorem box27689_3_gram32_right_eq : splitChild? row27689Orientation.signs box27689_3_gram32_run0 0 0 3 7 (90406185272195) true = box27689_3_gram32_right := by decide +kernel

private def box27689_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram32_left.bind (run row27689Orientation.signs 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490b375b175a175b265b07285a752b6b265b083b5738573b273a2735273807361527051503132a0213052b675a3b573b273a27352735371a05132a0a940b375a17575a3b573a2735371a05132a0a17575a3a2735371a051403132a0a17575a3a273b173a07350734371a0517051327043a7a387a187b375a17575a3817350737031))).map Grid.toRows)
private def box27689_3_gram33_run0 : Option (Grid 12) := box27689_3_gram33_run0Rows.map Grid.ofRows
private theorem box27689_3_gram33_run0_eq : (box27689_3_gram32_left.bind (run row27689Orientation.signs 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490b375b175a175b265b07285a752b6b265b083b5738573b273a2735273807361527051503132a0213052b675a3b573b273a27352735371a05132a0a940b375a17575a3b573a2735371a05132a0a17575a3a2735371a051403132a0a17575a3a273b173a07350734371a0517051327043a7a387a187b375a17575a3817350737031)) = box27689_3_gram33_run0 := by decide +kernel

private def box27689_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram33_run0.bind (run row27689Orientation.signs 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490b375b175a175b265b07285a752b6b265b083b5738573b273a2735273807361527051503132a0213052b675a3b573b273a27352735371a05132a0a940b375a175))).map Grid.toRows)
private def box27689_3_gram33_run32 : Option (Grid 12) := box27689_3_gram33_run32Rows.map Grid.ofRows
private theorem box27689_3_gram33_run32_eq : (box27689_3_gram33_run0.bind (run row27689Orientation.signs 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490b375b175a175b265b07285a752b6b265b083b5738573b273a2735273807361527051503132a0213052b675a3b573b273a27352735371a05132a0a940b375a175)) = box27689_3_gram33_run32 := by decide +kernel

private def box27689_3_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram33_run32.bind (run row27689Orientation.signs 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490))).map Grid.toRows)
private def box27689_3_gram33_run64 : Option (Grid 12) := box27689_3_gram33_run64Rows.map Grid.ofRows
private theorem box27689_3_gram33_run64_eq : (box27689_3_gram33_run32.bind (run row27689Orientation.signs 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490)) = box27689_3_gram33_run64 := by decide +kernel

private def box27689_3_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram33_run64.bind (run row27689Orientation.signs 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b2735273))).map Grid.toRows)
private def box27689_3_gram33_run96 : Option (Grid 12) := box27689_3_gram33_run96Rows.map Grid.ofRows
private theorem box27689_3_gram33_run96_eq : (box27689_3_gram33_run64.bind (run row27689Orientation.signs 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b2735273)) = box27689_3_gram33_run96 := by decide +kernel

private theorem box27689_3_gram33_run : box27689_3_gram32_left.bind (run row27689Orientation.signs 128 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490b375b175a175b265b07285a752b6b265b083b5738573b273a2735273807361527051503132a0213052b675a3b573b273a27352735371a05132a0a940b375a17575a3b573a2735371a05132a0a17575a3a2735371a051403132a0a17575a3a273b173a07350734371a0517051327043a7a387a187b375a17575a3817350737031) = box27689_3_gram33_run96 :=
  run_from_eq row27689Orientation.signs 32 96 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490b375b175a175b265b07285a752b6b265b083b5738573b273a2735273807361527051503132a0213052b675a3b573b273a27352735371a05132a0a940b375a17575a3b573a2735371a05132a0a17575a3a2735371a051403132a0a17575a3a273b173a07350734371a0517051327043a7a387a187b375a17575a3817350737031 box27689_3_gram33_run0_eq (run_from_eq row27689Orientation.signs 32 64 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490b375b175a175b265b07285a752b6b265b083b5738573b273a2735273807361527051503132a0213052b675a3b573b273a27352735371a05132a0a940b375a175 box27689_3_gram33_run32_eq (run_from_eq row27689Orientation.signs 32 32 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490 box27689_3_gram33_run64_eq (box27689_3_gram33_run96_eq)))

private def box27689_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram33_run96 0 0 1 7 (-52160270458443) false).map Grid.toRows)
private def box27689_3_gram33_left : Option (Grid 12) := box27689_3_gram33_leftRows.map Grid.ofRows
private theorem box27689_3_gram33_left_eq : splitChild? row27689Orientation.signs box27689_3_gram33_run96 0 0 1 7 (-52160270458443) false = box27689_3_gram33_left := by decide +kernel

private def box27689_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram33_run96 0 0 1 7 (-52160270458443) true).map Grid.toRows)
private def box27689_3_gram33_right : Option (Grid 12) := box27689_3_gram33_rightRows.map Grid.ofRows
private theorem box27689_3_gram33_right_eq : splitChild? row27689Orientation.signs box27689_3_gram33_run96 0 0 1 7 (-52160270458443) true = box27689_3_gram33_right := by decide +kernel

private def box27689_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram33_left.bind (run row27689Orientation.signs 7 0x40966094607276b196b064b09640))).map Grid.toRows)
private def box27689_3_gram34_run0 : Option (Grid 12) := box27689_3_gram34_run0Rows.map Grid.ofRows
private theorem box27689_3_gram34_run0_eq : (box27689_3_gram33_left.bind (run row27689Orientation.signs 7 0x40966094607276b196b064b09640)) = box27689_3_gram34_run0 := by decide +kernel

private theorem box27689_3_gram34_run : box27689_3_gram33_left.bind (run row27689Orientation.signs 7 0x40966094607276b196b064b09640) = box27689_3_gram34_run0 :=
  box27689_3_gram34_run0_eq

def box27689_3_gram34 : Tree 12 := .close 7 0x40966094607276b196b064b09640
private theorem box27689_3_gram34_checked : box27689_3_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram34_run (by decide +kernel)

private def box27689_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram33_right.bind (run row27689Orientation.signs 7 0x6094607276b1705196b064b09640))).map Grid.toRows)
private def box27689_3_gram35_run0 : Option (Grid 12) := box27689_3_gram35_run0Rows.map Grid.ofRows
private theorem box27689_3_gram35_run0_eq : (box27689_3_gram33_right.bind (run row27689Orientation.signs 7 0x6094607276b1705196b064b09640)) = box27689_3_gram35_run0 := by decide +kernel

private theorem box27689_3_gram35_run : box27689_3_gram33_right.bind (run row27689Orientation.signs 7 0x6094607276b1705196b064b09640) = box27689_3_gram35_run0 :=
  box27689_3_gram35_run0_eq

def box27689_3_gram35 : Tree 12 := .close 7 0x6094607276b1705196b064b09640
private theorem box27689_3_gram35_checked : box27689_3_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram35_run (by decide +kernel)

def box27689_3_gram33 : Tree 12 := .split 128 0x64b76485b184b08476b2b072607286b176b196a0b490a6856175b265b184b084b27376b2b07286b176b1b571b49052b6b375b1756175b265b184b084b273527376b2b072607276b1b5715471b49052b6b3756175b265b184b08475a3b5715371705132a0b49052b6b18475a3b083b273a273527376b2b0725371a05132a0b490b375b175a175b265b07285a752b6b265b083b5738573b273a2735273807361527051503132a0213052b675a3b573b273a27352735371a05132a0a940b375a17575a3b573a2735371a05132a0a17575a3a2735371a051403132a0a17575a3a273b173a07350734371a0517051327043a7a387a187b375a17575a3817350737031 1 7 (-52160270458443) box27689_3_gram34 box27689_3_gram35
private theorem box27689_3_gram33_checked : box27689_3_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram33_run box27689_3_gram33_left_eq box27689_3_gram33_right_eq box27689_3_gram34_checked box27689_3_gram35_checked

private def box27689_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram32_right.bind (run row27689Orientation.signs 32 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b2614351705140317621b176b175617575a3b193b08391435471537143517621218084a7b375617575a3807376b2547153717051b2a8b27675a3ba93b573827332a0a94076b2a0515031403153714351b276b375a17575a3b573a45354715371435175a35471537175a3537161a575a3a973a073a387a187a087817380735073537143717031))).map Grid.toRows)
private def box27689_3_gram36_run0 : Option (Grid 12) := box27689_3_gram36_run0Rows.map Grid.ofRows
private theorem box27689_3_gram36_run0_eq : (box27689_3_gram32_right.bind (run row27689Orientation.signs 32 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b2614351705140317621b176b175617575a3b193b08391435471537143517621218084a7b375617575a3807376b2547153717051b2a8b27675a3ba93b573827332a0a94076b2a0515031403153714351b276b375a17575a3b573a45354715371435175a35471537175a3537161a575a3a973a073a387a187a087817380735073537143717031)) = box27689_3_gram36_run0 := by decide +kernel

private def box27689_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram36_run0.bind (run row27689Orientation.signs 32 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b2614351705140317621b176b175617575a3b193b08391435471537143517621218084a7b375617575a3807376b2547153717051b2a8b27675a3ba93b573827332a0a94076b2))).map Grid.toRows)
private def box27689_3_gram36_run32 : Option (Grid 12) := box27689_3_gram36_run32Rows.map Grid.ofRows
private theorem box27689_3_gram36_run32_eq : (box27689_3_gram36_run0.bind (run row27689Orientation.signs 32 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b2614351705140317621b176b175617575a3b193b08391435471537143517621218084a7b375617575a3807376b2547153717051b2a8b27675a3ba93b573827332a0a94076b2)) = box27689_3_gram36_run32 := by decide +kernel

private def box27689_3_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram36_run32.bind (run row27689Orientation.signs 17 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b26143517051))).map Grid.toRows)
private def box27689_3_gram36_run64 : Option (Grid 12) := box27689_3_gram36_run64Rows.map Grid.ofRows
private theorem box27689_3_gram36_run64_eq : (box27689_3_gram36_run32.bind (run row27689Orientation.signs 17 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b26143517051)) = box27689_3_gram36_run64 := by decide +kernel

private theorem box27689_3_gram36_run : box27689_3_gram32_right.bind (run row27689Orientation.signs 81 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b2614351705140317621b176b175617575a3b193b08391435471537143517621218084a7b375617575a3807376b2547153717051b2a8b27675a3ba93b573827332a0a94076b2a0515031403153714351b276b375a17575a3b573a45354715371435175a35471537175a3537161a575a3a973a073a387a187a087817380735073537143717031) = box27689_3_gram36_run64 :=
  run_from_eq row27689Orientation.signs 32 49 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b2614351705140317621b176b175617575a3b193b08391435471537143517621218084a7b375617575a3807376b2547153717051b2a8b27675a3ba93b573827332a0a94076b2a0515031403153714351b276b375a17575a3b573a45354715371435175a35471537175a3537161a575a3a973a073a387a187a087817380735073537143717031 box27689_3_gram36_run0_eq (run_from_eq row27689Orientation.signs 32 17 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b2614351705140317621b176b175617575a3b193b08391435471537143517621218084a7b375617575a3807376b2547153717051b2a8b27675a3ba93b573827332a0a94076b2 box27689_3_gram36_run32_eq (box27689_3_gram36_run64_eq))

private def box27689_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram36_run64 0 0 1 7 (-52160270458443) false).map Grid.toRows)
private def box27689_3_gram36_left : Option (Grid 12) := box27689_3_gram36_leftRows.map Grid.ofRows
private theorem box27689_3_gram36_left_eq : splitChild? row27689Orientation.signs box27689_3_gram36_run64 0 0 1 7 (-52160270458443) false = box27689_3_gram36_left := by decide +kernel

private def box27689_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram36_run64 0 0 1 7 (-52160270458443) true).map Grid.toRows)
private def box27689_3_gram36_right : Option (Grid 12) := box27689_3_gram36_rightRows.map Grid.ofRows
private theorem box27689_3_gram36_right_eq : splitChild? row27689Orientation.signs box27689_3_gram36_run64 0 0 1 7 (-52160270458443) true = box27689_3_gram36_right := by decide +kernel

private def box27689_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram36_left.bind (run row27689Orientation.signs 7 0xb084807370b2b072b2617051b490))).map Grid.toRows)
private def box27689_3_gram37_run0 : Option (Grid 12) := box27689_3_gram37_run0Rows.map Grid.ofRows
private theorem box27689_3_gram37_run0_eq : (box27689_3_gram36_left.bind (run row27689Orientation.signs 7 0xb084807370b2b072b2617051b490)) = box27689_3_gram37_run0 := by decide +kernel

private theorem box27689_3_gram37_run : box27689_3_gram36_left.bind (run row27689Orientation.signs 7 0xb084807370b2b072b2617051b490) = box27689_3_gram37_run0 :=
  box27689_3_gram37_run0_eq

def box27689_3_gram37 : Tree 12 := .close 7 0xb084807370b2b072b2617051b490
private theorem box27689_3_gram37_checked : box27689_3_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram37_run (by decide +kernel)

private def box27689_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram36_right.bind (run row27689Orientation.signs 7 0xb084807370b2b072b2617051b490))).map Grid.toRows)
private def box27689_3_gram38_run0 : Option (Grid 12) := box27689_3_gram38_run0Rows.map Grid.ofRows
private theorem box27689_3_gram38_run0_eq : (box27689_3_gram36_right.bind (run row27689Orientation.signs 7 0xb084807370b2b072b2617051b490)) = box27689_3_gram38_run0 := by decide +kernel

private theorem box27689_3_gram38_run : box27689_3_gram36_right.bind (run row27689Orientation.signs 7 0xb084807370b2b072b2617051b490) = box27689_3_gram38_run0 :=
  box27689_3_gram38_run0_eq

def box27689_3_gram38 : Tree 12 := .close 7 0xb084807370b2b072b2617051b490
private theorem box27689_3_gram38_checked : box27689_3_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram38_run (by decide +kernel)

def box27689_3_gram36 : Tree 12 := .split 81 0xb1766175b184b084b072b26140317621b490b176617575a3b0725371b2614351705140317621b176b175617575a3b193b08391435471537143517621218084a7b375617575a3807376b2547153717051b2a8b27675a3ba93b573827332a0a94076b2a0515031403153714351b276b375a17575a3b573a45354715371435175a35471537175a3537161a575a3a973a073a387a187a087817380735073537143717031 1 7 (-52160270458443) box27689_3_gram37 box27689_3_gram38
private theorem box27689_3_gram36_checked : box27689_3_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram36_run box27689_3_gram36_left_eq box27689_3_gram36_right_eq box27689_3_gram37_checked box27689_3_gram38_checked

def box27689_3_gram32 : Tree 12 := .split 7 0xa97475a375a1a471a18786718271 3 7 (90406185272195) box27689_3_gram33 box27689_3_gram36
private theorem box27689_3_gram32_checked : box27689_3_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram32_run box27689_3_gram32_left_eq box27689_3_gram32_right_eq box27689_3_gram33_checked box27689_3_gram36_checked

private def box27689_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram31_right.bind (run row27689Orientation.signs 10 0xb193a471a031a187b375a1759174817475a37541))).map Grid.toRows)
private def box27689_3_gram39_run0 : Option (Grid 12) := box27689_3_gram39_run0Rows.map Grid.ofRows
private theorem box27689_3_gram39_run0_eq : (box27689_3_gram31_right.bind (run row27689Orientation.signs 10 0xb193a471a031a187b375a1759174817475a37541)) = box27689_3_gram39_run0 := by decide +kernel

private theorem box27689_3_gram39_run : box27689_3_gram31_right.bind (run row27689Orientation.signs 10 0xb193a471a031a187b375a1759174817475a37541) = box27689_3_gram39_run0 :=
  box27689_3_gram39_run0_eq

private def box27689_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram39_run0 0 0 3 7 (90406185272195) false).map Grid.toRows)
private def box27689_3_gram39_left : Option (Grid 12) := box27689_3_gram39_leftRows.map Grid.ofRows
private theorem box27689_3_gram39_left_eq : splitChild? row27689Orientation.signs box27689_3_gram39_run0 0 0 3 7 (90406185272195) false = box27689_3_gram39_left := by decide +kernel

private def box27689_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram39_run0 0 0 3 7 (90406185272195) true).map Grid.toRows)
private def box27689_3_gram39_right : Option (Grid 12) := box27689_3_gram39_rightRows.map Grid.ofRows
private theorem box27689_3_gram39_right_eq : splitChild? row27689Orientation.signs box27689_3_gram39_run0 0 0 3 7 (90406185272195) true = box27689_3_gram39_right := by decide +kernel

private def box27689_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram39_left.bind (run row27689Orientation.signs 32 0xb285b2758275b26575a38573827353a2b562a35252b6b26552a3b273a273b571537132a085a752b6b37575a3a273a073b571537132a0a387b17575a3b573b173a07353717031))).map Grid.toRows)
private def box27689_3_gram40_run0 : Option (Grid 12) := box27689_3_gram40_run0Rows.map Grid.ofRows
private theorem box27689_3_gram40_run0_eq : (box27689_3_gram39_left.bind (run row27689Orientation.signs 32 0xb285b2758275b26575a38573827353a2b562a35252b6b26552a3b273a273b571537132a085a752b6b37575a3a273a073b571537132a0a387b17575a3b573b173a07353717031)) = box27689_3_gram40_run0 := by decide +kernel

private def box27689_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram40_run0.bind (run row27689Orientation.signs 3 0xb285b2758275))).map Grid.toRows)
private def box27689_3_gram40_run32 : Option (Grid 12) := box27689_3_gram40_run32Rows.map Grid.ofRows
private theorem box27689_3_gram40_run32_eq : (box27689_3_gram40_run0.bind (run row27689Orientation.signs 3 0xb285b2758275)) = box27689_3_gram40_run32 := by decide +kernel

private theorem box27689_3_gram40_run : box27689_3_gram39_left.bind (run row27689Orientation.signs 35 0xb285b2758275b26575a38573827353a2b562a35252b6b26552a3b273a273b571537132a085a752b6b37575a3a273a073b571537132a0a387b17575a3b573b173a07353717031) = box27689_3_gram40_run32 :=
  run_from_eq row27689Orientation.signs 32 3 0xb285b2758275b26575a38573827353a2b562a35252b6b26552a3b273a273b571537132a085a752b6b37575a3a273a073b571537132a0a387b17575a3b573b173a07353717031 box27689_3_gram40_run0_eq (box27689_3_gram40_run32_eq)

def box27689_3_gram40 : Tree 12 := .close 35 0xb285b2758275b26575a38573827353a2b562a35252b6b26552a3b273a273b571537132a085a752b6b37575a3a273a073b571537132a0a387b17575a3b573b173a07353717031
private theorem box27689_3_gram40_checked : box27689_3_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram40_run (by decide +kernel)

private def box27689_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram39_right.bind (run row27689Orientation.signs 32 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175b26552a390a3a253b562a940b2a852b6b27652a390a3ba93b193b0838273b57132a0a940b2a8b375ba93b19382738073b571a0517051503132a0a940b375a17575a3b1939143a0435043b571a0515341403143a7b375b175a17575a354a3504354a15481b571a471847143a7a387a187a17575a38573b1738173a07343717031))).map Grid.toRows)
private def box27689_3_gram41_run0 : Option (Grid 12) := box27689_3_gram41_run0Rows.map Grid.ofRows
private theorem box27689_3_gram41_run0_eq : (box27689_3_gram39_right.bind (run row27689Orientation.signs 32 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175b26552a390a3a253b562a940b2a852b6b27652a390a3ba93b193b0838273b57132a0a940b2a8b375ba93b19382738073b571a0517051503132a0a940b375a17575a3b1939143a0435043b571a0515341403143a7b375b175a17575a354a3504354a15481b571a471847143a7a387a187a17575a38573b1738173a07343717031)) = box27689_3_gram41_run0 := by decide +kernel

private def box27689_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram41_run0.bind (run row27689Orientation.signs 32 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175b26552a390a3a253b562a940b2a852b6b27652a390a3ba93b193b0838273b57132a0a940b2a8b375ba93b19382738073b571a0517051503132a0a940b375a175))).map Grid.toRows)
private def box27689_3_gram41_run32 : Option (Grid 12) := box27689_3_gram41_run32Rows.map Grid.ofRows
private theorem box27689_3_gram41_run32_eq : (box27689_3_gram41_run0.bind (run row27689Orientation.signs 32 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175b26552a390a3a253b562a940b2a852b6b27652a390a3ba93b193b0838273b57132a0a940b2a8b375ba93b19382738073b571a0517051503132a0a940b375a175)) = box27689_3_gram41_run32 := by decide +kernel

private def box27689_3_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram41_run32.bind (run row27689Orientation.signs 17 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175))).map Grid.toRows)
private def box27689_3_gram41_run64 : Option (Grid 12) := box27689_3_gram41_run64Rows.map Grid.ofRows
private theorem box27689_3_gram41_run64_eq : (box27689_3_gram41_run32.bind (run row27689Orientation.signs 17 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175)) = box27689_3_gram41_run64 := by decide +kernel

private theorem box27689_3_gram41_run : box27689_3_gram39_right.bind (run row27689Orientation.signs 81 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175b26552a390a3a253b562a940b2a852b6b27652a390a3ba93b193b0838273b57132a0a940b2a8b375ba93b19382738073b571a0517051503132a0a940b375a17575a3b1939143a0435043b571a0515341403143a7b375b175a17575a354a3504354a15481b571a471847143a7a387a187a17575a38573b1738173a07343717031) = box27689_3_gram41_run64 :=
  run_from_eq row27689Orientation.signs 32 49 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175b26552a390a3a253b562a940b2a852b6b27652a390a3ba93b193b0838273b57132a0a940b2a8b375ba93b19382738073b571a0517051503132a0a940b375a17575a3b1939143a0435043b571a0515341403143a7b375b175a17575a354a3504354a15481b571a471847143a7a387a187a17575a38573b1738173a07343717031 box27689_3_gram41_run0_eq (run_from_eq row27689Orientation.signs 32 17 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175b26552a390a3a253b562a940b2a852b6b27652a390a3ba93b193b0838273b57132a0a940b2a8b375ba93b19382738073b571a0517051503132a0a940b375a175 box27689_3_gram41_run32_eq (box27689_3_gram41_run64_eq))

def box27689_3_gram41 : Tree 12 := .close 81 0xb09490a3b073b753b45353a2b572b072b562b781b481a940b2a882a752b6b375b175b26552a390a3a253b562a940b2a852b6b27652a390a3ba93b193b0838273b57132a0a940b2a8b375ba93b19382738073b571a0517051503132a0a940b375a17575a3b1939143a0435043b571a0515341403143a7b375b175a17575a354a3504354a15481b571a471847143a7a387a187a17575a38573b1738173a07343717031
private theorem box27689_3_gram41_checked : box27689_3_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram41_run (by decide +kernel)

def box27689_3_gram39 : Tree 12 := .split 10 0xb193a471a031a187b375a1759174817475a37541 3 7 (90406185272195) box27689_3_gram40 box27689_3_gram41
private theorem box27689_3_gram39_checked : box27689_3_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram39_run box27689_3_gram39_left_eq box27689_3_gram39_right_eq box27689_3_gram40_checked box27689_3_gram41_checked

def box27689_3_gram31 : Tree 12 := .split 1 0xa387 1 7 (-40382935357843) box27689_3_gram32 box27689_3_gram39
private theorem box27689_3_gram31_checked : box27689_3_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram31_run box27689_3_gram31_left_eq box27689_3_gram31_right_eq box27689_3_gram32_checked box27689_3_gram39_checked

def box27689_3_gram23 : Tree 12 := .split 0 0x0 3 7 (67434296973385) box27689_3_gram24 box27689_3_gram31
private theorem box27689_3_gram23_checked : box27689_3_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram23_run box27689_3_gram23_left_eq box27689_3_gram23_right_eq box27689_3_gram24_checked box27689_3_gram31_checked

def box27689_3_gram5 : Tree 12 := .split 0 0x0 1 7 (-63937605559043) box27689_3_gram6 box27689_3_gram23
theorem box27689_3_gram5_checked : box27689_3_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram5_run box27689_3_gram5_left_eq box27689_3_gram5_right_eq box27689_3_gram6_checked box27689_3_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
