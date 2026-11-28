module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram366_right.bind (run row12112Orientation.signs 15 0x728332102130321021303210213061203210425365826032823172302130))).map Grid.toRows)
private def box12112_12_gram476_run0 : Option (Grid 12) := box12112_12_gram476_run0Rows.map Grid.ofRows
private theorem box12112_12_gram476_run0_eq : (box12112_12_gram366_right.bind (run row12112Orientation.signs 15 0x728332102130321021303210213061203210425365826032823172302130)) = box12112_12_gram476_run0 := by decide +kernel

private theorem box12112_12_gram476_run : box12112_12_gram366_right.bind (run row12112Orientation.signs 15 0x728332102130321021303210213061203210425365826032823172302130) = box12112_12_gram476_run0 :=
  box12112_12_gram476_run0_eq

private def box12112_12_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram476_run0 0 0 3 6 (62262754689195) false).map Grid.toRows)
private def box12112_12_gram476_left : Option (Grid 12) := box12112_12_gram476_leftRows.map Grid.ofRows
private theorem box12112_12_gram476_left_eq : splitChild? row12112Orientation.signs box12112_12_gram476_run0 0 0 3 6 (62262754689195) false = box12112_12_gram476_left := by decide +kernel

private def box12112_12_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram476_run0 0 0 3 6 (62262754689195) true).map Grid.toRows)
private def box12112_12_gram476_right : Option (Grid 12) := box12112_12_gram476_rightRows.map Grid.ofRows
private theorem box12112_12_gram476_right_eq : splitChild? row12112Orientation.signs box12112_12_gram476_run0 0 0 3 6 (62262754689195) true = box12112_12_gram476_right := by decide +kernel

private def box12112_12_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram476_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_12_gram477_run0 : Option (Grid 12) := box12112_12_gram477_run0Rows.map Grid.ofRows
private theorem box12112_12_gram477_run0_eq : (box12112_12_gram476_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_12_gram477_run0 := by decide +kernel

private theorem box12112_12_gram477_run : box12112_12_gram476_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_12_gram477_run0 :=
  box12112_12_gram477_run0_eq

private def box12112_12_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram477_run0 0 0 3 6 (38275011048465) false).map Grid.toRows)
private def box12112_12_gram477_left : Option (Grid 12) := box12112_12_gram477_leftRows.map Grid.ofRows
private theorem box12112_12_gram477_left_eq : splitChild? row12112Orientation.signs box12112_12_gram477_run0 0 0 3 6 (38275011048465) false = box12112_12_gram477_left := by decide +kernel

private def box12112_12_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram477_run0 0 0 3 6 (38275011048465) true).map Grid.toRows)
private def box12112_12_gram477_right : Option (Grid 12) := box12112_12_gram477_rightRows.map Grid.ofRows
private theorem box12112_12_gram477_right_eq : splitChild? row12112Orientation.signs box12112_12_gram477_run0 0 0 3 6 (38275011048465) true = box12112_12_gram477_right := by decide +kernel

private def box12112_12_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram477_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_12_gram478_run0 : Option (Grid 12) := box12112_12_gram478_run0Rows.map Grid.ofRows
private theorem box12112_12_gram478_run0_eq : (box12112_12_gram477_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_12_gram478_run0 := by decide +kernel

private theorem box12112_12_gram478_run : box12112_12_gram477_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_12_gram478_run0 :=
  box12112_12_gram478_run0_eq

private def box12112_12_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram478_run0 0 0 2 8 (-132978308083090) false).map Grid.toRows)
private def box12112_12_gram478_left : Option (Grid 12) := box12112_12_gram478_leftRows.map Grid.ofRows
private theorem box12112_12_gram478_left_eq : splitChild? row12112Orientation.signs box12112_12_gram478_run0 0 0 2 8 (-132978308083090) false = box12112_12_gram478_left := by decide +kernel

private def box12112_12_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram478_run0 0 0 2 8 (-132978308083090) true).map Grid.toRows)
private def box12112_12_gram478_right : Option (Grid 12) := box12112_12_gram478_rightRows.map Grid.ofRows
private theorem box12112_12_gram478_right_eq : splitChild? row12112Orientation.signs box12112_12_gram478_run0 0 0 2 8 (-132978308083090) true = box12112_12_gram478_right := by decide +kernel

private def box12112_12_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram478_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram479_run0 : Option (Grid 12) := box12112_12_gram479_run0Rows.map Grid.ofRows
private theorem box12112_12_gram479_run0_eq : (box12112_12_gram478_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram479_run0 := by decide +kernel

private theorem box12112_12_gram479_run : box12112_12_gram478_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram479_run0 :=
  box12112_12_gram479_run0_eq

def box12112_12_gram479 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram479_checked : box12112_12_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram478_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram479_run (by decide +kernel)

private def box12112_12_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram478_right.bind (run row12112Orientation.signs 2 0x92718132))).map Grid.toRows)
private def box12112_12_gram480_run0 : Option (Grid 12) := box12112_12_gram480_run0Rows.map Grid.ofRows
private theorem box12112_12_gram480_run0_eq : (box12112_12_gram478_right.bind (run row12112Orientation.signs 2 0x92718132)) = box12112_12_gram480_run0 := by decide +kernel

private theorem box12112_12_gram480_run : box12112_12_gram478_right.bind (run row12112Orientation.signs 2 0x92718132) = box12112_12_gram480_run0 :=
  box12112_12_gram480_run0_eq

private def box12112_12_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram480_run0 0 0 3 6 (26281139228100) false).map Grid.toRows)
private def box12112_12_gram480_left : Option (Grid 12) := box12112_12_gram480_leftRows.map Grid.ofRows
private theorem box12112_12_gram480_left_eq : splitChild? row12112Orientation.signs box12112_12_gram480_run0 0 0 3 6 (26281139228100) false = box12112_12_gram480_left := by decide +kernel

private def box12112_12_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram480_run0 0 0 3 6 (26281139228100) true).map Grid.toRows)
private def box12112_12_gram480_right : Option (Grid 12) := box12112_12_gram480_rightRows.map Grid.ofRows
private theorem box12112_12_gram480_right_eq : splitChild? row12112Orientation.signs box12112_12_gram480_run0 0 0 3 6 (26281139228100) true = box12112_12_gram480_right := by decide +kernel

private def box12112_12_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram480_left.bind (run row12112Orientation.signs 32 0x632060988096908680639071903186906098938680639031869091839362905292865063658290718690706395829562927190719031768391838673706393628632763265326032))).map Grid.toRows)
private def box12112_12_gram481_run0 : Option (Grid 12) := box12112_12_gram481_run0Rows.map Grid.ofRows
private theorem box12112_12_gram481_run0_eq : (box12112_12_gram480_left.bind (run row12112Orientation.signs 32 0x632060988096908680639071903186906098938680639031869091839362905292865063658290718690706395829562927190719031768391838673706393628632763265326032)) = box12112_12_gram481_run0 := by decide +kernel

private def box12112_12_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram481_run0.bind (run row12112Orientation.signs 4 0x6320609880969086))).map Grid.toRows)
private def box12112_12_gram481_run32 : Option (Grid 12) := box12112_12_gram481_run32Rows.map Grid.ofRows
private theorem box12112_12_gram481_run32_eq : (box12112_12_gram481_run0.bind (run row12112Orientation.signs 4 0x6320609880969086)) = box12112_12_gram481_run32 := by decide +kernel

private theorem box12112_12_gram481_run : box12112_12_gram480_left.bind (run row12112Orientation.signs 36 0x632060988096908680639071903186906098938680639031869091839362905292865063658290718690706395829562927190719031768391838673706393628632763265326032) = box12112_12_gram481_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x632060988096908680639071903186906098938680639031869091839362905292865063658290718690706395829562927190719031768391838673706393628632763265326032 box12112_12_gram481_run0_eq (box12112_12_gram481_run32_eq)

def box12112_12_gram481 : Tree 12 := .close 36 0x632060988096908680639071903186906098938680639031869091839362905292865063658290718690706395829562927190719031768391838673706393628632763265326032
private theorem box12112_12_gram481_checked : box12112_12_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram480_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram481_run (by decide +kernel)

private def box12112_12_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram480_right.bind (run row12112Orientation.signs 9 0x907140317063439176839183936290626032))).map Grid.toRows)
private def box12112_12_gram482_run0 : Option (Grid 12) := box12112_12_gram482_run0Rows.map Grid.ofRows
private theorem box12112_12_gram482_run0_eq : (box12112_12_gram480_right.bind (run row12112Orientation.signs 9 0x907140317063439176839183936290626032)) = box12112_12_gram482_run0 := by decide +kernel

private theorem box12112_12_gram482_run : box12112_12_gram480_right.bind (run row12112Orientation.signs 9 0x907140317063439176839183936290626032) = box12112_12_gram482_run0 :=
  box12112_12_gram482_run0_eq

private def box12112_12_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram482_run0 0 0 2 3 (89566754312764) false).map Grid.toRows)
private def box12112_12_gram482_left : Option (Grid 12) := box12112_12_gram482_leftRows.map Grid.ofRows
private theorem box12112_12_gram482_left_eq : splitChild? row12112Orientation.signs box12112_12_gram482_run0 0 0 2 3 (89566754312764) false = box12112_12_gram482_left := by decide +kernel

private def box12112_12_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram482_run0 0 0 2 3 (89566754312764) true).map Grid.toRows)
private def box12112_12_gram482_right : Option (Grid 12) := box12112_12_gram482_rightRows.map Grid.ofRows
private theorem box12112_12_gram482_right_eq : splitChild? row12112Orientation.signs box12112_12_gram482_run0 0 0 2 3 (89566754312764) true = box12112_12_gram482_right := by decide +kernel

private def box12112_12_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram482_left.bind (run row12112Orientation.signs 32 0x8410819680964096908661948493819391839362906290714031869064309286718381638063439190718690918370639362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_12_gram483_run0 : Option (Grid 12) := box12112_12_gram483_run0Rows.map Grid.ofRows
private theorem box12112_12_gram483_run0_eq : (box12112_12_gram482_left.bind (run row12112Orientation.signs 32 0x8410819680964096908661948493819391839362906290714031869064309286718381638063439190718690918370639362906281528632813261325132603292712130)) = box12112_12_gram483_run0 := by decide +kernel

private def box12112_12_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram483_run0.bind (run row12112Orientation.signs 2 0x84108196))).map Grid.toRows)
private def box12112_12_gram483_run32 : Option (Grid 12) := box12112_12_gram483_run32Rows.map Grid.ofRows
private theorem box12112_12_gram483_run32_eq : (box12112_12_gram483_run0.bind (run row12112Orientation.signs 2 0x84108196)) = box12112_12_gram483_run32 := by decide +kernel

private theorem box12112_12_gram483_run : box12112_12_gram482_left.bind (run row12112Orientation.signs 34 0x8410819680964096908661948493819391839362906290714031869064309286718381638063439190718690918370639362906281528632813261325132603292712130) = box12112_12_gram483_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8410819680964096908661948493819391839362906290714031869064309286718381638063439190718690918370639362906281528632813261325132603292712130 box12112_12_gram483_run0_eq (box12112_12_gram483_run32_eq)

def box12112_12_gram483 : Tree 12 := .close 34 0x8410819680964096908661948493819391839362906290714031869064309286718381638063439190718690918370639362906281528632813261325132603292712130
private theorem box12112_12_gram483_checked : box12112_12_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram483_run (by decide +kernel)

private def box12112_12_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram482_right.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_12_gram484_run0 : Option (Grid 12) := box12112_12_gram484_run0Rows.map Grid.ofRows
private theorem box12112_12_gram484_run0_eq : (box12112_12_gram482_right.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_12_gram484_run0 := by decide +kernel

private theorem box12112_12_gram484_run : box12112_12_gram482_right.bind (run row12112Orientation.signs 2 0x82968632) = box12112_12_gram484_run0 :=
  box12112_12_gram484_run0_eq

def box12112_12_gram484 : Tree 12 := .close 2 0x82968632
private theorem box12112_12_gram484_checked : box12112_12_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram482_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram484_run (by decide +kernel)

def box12112_12_gram482 : Tree 12 := .split 9 0x907140317063439176839183936290626032 2 3 (89566754312764) box12112_12_gram483 box12112_12_gram484
private theorem box12112_12_gram482_checked : box12112_12_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram482_run box12112_12_gram482_left_eq box12112_12_gram482_right_eq box12112_12_gram483_checked box12112_12_gram484_checked

def box12112_12_gram480 : Tree 12 := .split 2 0x92718132 3 6 (26281139228100) box12112_12_gram481 box12112_12_gram482
private theorem box12112_12_gram480_checked : box12112_12_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram480_run box12112_12_gram480_left_eq box12112_12_gram480_right_eq box12112_12_gram481_checked box12112_12_gram482_checked

def box12112_12_gram478 : Tree 12 := .split 1 0x8632 2 8 (-132978308083090) box12112_12_gram479 box12112_12_gram480
private theorem box12112_12_gram478_checked : box12112_12_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram478_run box12112_12_gram478_left_eq box12112_12_gram478_right_eq box12112_12_gram479_checked box12112_12_gram480_checked

private def box12112_12_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram477_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_12_gram485_run0 : Option (Grid 12) := box12112_12_gram485_run0Rows.map Grid.ofRows
private theorem box12112_12_gram485_run0_eq : (box12112_12_gram477_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_12_gram485_run0 := by decide +kernel

private theorem box12112_12_gram485_run : box12112_12_gram477_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_12_gram485_run0 :=
  box12112_12_gram485_run0_eq

private def box12112_12_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram485_run0 0 0 2 8 (-132978308083090) false).map Grid.toRows)
private def box12112_12_gram485_left : Option (Grid 12) := box12112_12_gram485_leftRows.map Grid.ofRows
private theorem box12112_12_gram485_left_eq : splitChild? row12112Orientation.signs box12112_12_gram485_run0 0 0 2 8 (-132978308083090) false = box12112_12_gram485_left := by decide +kernel

private def box12112_12_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram485_run0 0 0 2 8 (-132978308083090) true).map Grid.toRows)
private def box12112_12_gram485_right : Option (Grid 12) := box12112_12_gram485_rightRows.map Grid.ofRows
private theorem box12112_12_gram485_right_eq : splitChild? row12112Orientation.signs box12112_12_gram485_run0 0 0 2 8 (-132978308083090) true = box12112_12_gram485_right := by decide +kernel

private def box12112_12_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram485_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram486_run0 : Option (Grid 12) := box12112_12_gram486_run0Rows.map Grid.ofRows
private theorem box12112_12_gram486_run0_eq : (box12112_12_gram485_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram486_run0 := by decide +kernel

private theorem box12112_12_gram486_run : box12112_12_gram485_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram486_run0 :=
  box12112_12_gram486_run0_eq

def box12112_12_gram486 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram486_checked : box12112_12_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram485_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram486_run (by decide +kernel)

private def box12112_12_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram485_right.bind (run row12112Orientation.signs 4 0x9271728586328132))).map Grid.toRows)
private def box12112_12_gram487_run0 : Option (Grid 12) := box12112_12_gram487_run0Rows.map Grid.ofRows
private theorem box12112_12_gram487_run0_eq : (box12112_12_gram485_right.bind (run row12112Orientation.signs 4 0x9271728586328132)) = box12112_12_gram487_run0 := by decide +kernel

private theorem box12112_12_gram487_run : box12112_12_gram485_right.bind (run row12112Orientation.signs 4 0x9271728586328132) = box12112_12_gram487_run0 :=
  box12112_12_gram487_run0_eq

private def box12112_12_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram487_run0 0 0 3 6 (50268882868830) false).map Grid.toRows)
private def box12112_12_gram487_left : Option (Grid 12) := box12112_12_gram487_leftRows.map Grid.ofRows
private theorem box12112_12_gram487_left_eq : splitChild? row12112Orientation.signs box12112_12_gram487_run0 0 0 3 6 (50268882868830) false = box12112_12_gram487_left := by decide +kernel

private def box12112_12_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram487_run0 0 0 3 6 (50268882868830) true).map Grid.toRows)
private def box12112_12_gram487_right : Option (Grid 12) := box12112_12_gram487_rightRows.map Grid.ofRows
private theorem box12112_12_gram487_right_eq : splitChild? row12112Orientation.signs box12112_12_gram487_run0 0 0 3 6 (50268882868830) true = box12112_12_gram487_right := by decide +kernel

private def box12112_12_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram487_left.bind (run row12112Orientation.signs 14 0xb26390714031b38770634391b86076839183b0639362906286326032))).map Grid.toRows)
private def box12112_12_gram488_run0 : Option (Grid 12) := box12112_12_gram488_run0Rows.map Grid.ofRows
private theorem box12112_12_gram488_run0_eq : (box12112_12_gram487_left.bind (run row12112Orientation.signs 14 0xb26390714031b38770634391b86076839183b0639362906286326032)) = box12112_12_gram488_run0 := by decide +kernel

private theorem box12112_12_gram488_run : box12112_12_gram487_left.bind (run row12112Orientation.signs 14 0xb26390714031b38770634391b86076839183b0639362906286326032) = box12112_12_gram488_run0 :=
  box12112_12_gram488_run0_eq

private def box12112_12_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram488_run0 0 0 2 3 (89566754312764) false).map Grid.toRows)
private def box12112_12_gram488_left : Option (Grid 12) := box12112_12_gram488_leftRows.map Grid.ofRows
private theorem box12112_12_gram488_left_eq : splitChild? row12112Orientation.signs box12112_12_gram488_run0 0 0 2 3 (89566754312764) false = box12112_12_gram488_left := by decide +kernel

private def box12112_12_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram488_run0 0 0 2 3 (89566754312764) true).map Grid.toRows)
private def box12112_12_gram488_right : Option (Grid 12) := box12112_12_gram488_rightRows.map Grid.ofRows
private theorem box12112_12_gram488_right_eq : splitChild? row12112Orientation.signs box12112_12_gram488_run0 0 0 2 3 (89566754312764) true = box12112_12_gram488_right := by decide +kernel

private def box12112_12_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram488_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b3424361643042304310429640966194b2637263b372907140314321643072857683b263b3724391752186904210728572839183b2637063b3729362906281528132613251326032927175212130))).map Grid.toRows)
private def box12112_12_gram489_run0 : Option (Grid 12) := box12112_12_gram489_run0Rows.map Grid.ofRows
private theorem box12112_12_gram489_run0_eq : (box12112_12_gram488_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b3424361643042304310429640966194b2637263b372907140314321643072857683b263b3724391752186904210728572839183b2637063b3729362906281528132613251326032927175212130)) = box12112_12_gram489_run0 := by decide +kernel

private def box12112_12_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram489_run0.bind (run row12112Orientation.signs 11 0x42b3b2634263b372b342436164304230431042964096))).map Grid.toRows)
private def box12112_12_gram489_run32 : Option (Grid 12) := box12112_12_gram489_run32Rows.map Grid.ofRows
private theorem box12112_12_gram489_run32_eq : (box12112_12_gram489_run0.bind (run row12112Orientation.signs 11 0x42b3b2634263b372b342436164304230431042964096)) = box12112_12_gram489_run32 := by decide +kernel

private theorem box12112_12_gram489_run : box12112_12_gram488_left.bind (run row12112Orientation.signs 43 0x42b3b2634263b372b3424361643042304310429640966194b2637263b372907140314321643072857683b263b3724391752186904210728572839183b2637063b3729362906281528132613251326032927175212130) = box12112_12_gram489_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x42b3b2634263b372b3424361643042304310429640966194b2637263b372907140314321643072857683b263b3724391752186904210728572839183b2637063b3729362906281528132613251326032927175212130 box12112_12_gram489_run0_eq (box12112_12_gram489_run32_eq)

def box12112_12_gram489 : Tree 12 := .close 43 0x42b3b2634263b372b3424361643042304310429640966194b2637263b372907140314321643072857683b263b3724391752186904210728572839183b2637063b3729362906281528132613251326032927175212130
private theorem box12112_12_gram489_checked : box12112_12_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram489_run (by decide +kernel)

private def box12112_12_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram488_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_12_gram490_run0 : Option (Grid 12) := box12112_12_gram490_run0Rows.map Grid.ofRows
private theorem box12112_12_gram490_run0_eq : (box12112_12_gram488_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_12_gram490_run0 := by decide +kernel

private theorem box12112_12_gram490_run : box12112_12_gram488_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_12_gram490_run0 :=
  box12112_12_gram490_run0_eq

def box12112_12_gram490 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_12_gram490_checked : box12112_12_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram490_run (by decide +kernel)

def box12112_12_gram488 : Tree 12 := .split 14 0xb26390714031b38770634391b86076839183b0639362906286326032 2 3 (89566754312764) box12112_12_gram489 box12112_12_gram490
private theorem box12112_12_gram488_checked : box12112_12_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram487_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram488_run box12112_12_gram488_left_eq box12112_12_gram488_right_eq box12112_12_gram489_checked box12112_12_gram490_checked

private def box12112_12_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram487_right.bind (run row12112Orientation.signs 8 0x86909071706376839183936290626032))).map Grid.toRows)
private def box12112_12_gram491_run0 : Option (Grid 12) := box12112_12_gram491_run0Rows.map Grid.ofRows
private theorem box12112_12_gram491_run0_eq : (box12112_12_gram487_right.bind (run row12112Orientation.signs 8 0x86909071706376839183936290626032)) = box12112_12_gram491_run0 := by decide +kernel

private theorem box12112_12_gram491_run : box12112_12_gram487_right.bind (run row12112Orientation.signs 8 0x86909071706376839183936290626032) = box12112_12_gram491_run0 :=
  box12112_12_gram491_run0_eq

private def box12112_12_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram491_run0 0 0 2 3 (89566754312764) false).map Grid.toRows)
private def box12112_12_gram491_left : Option (Grid 12) := box12112_12_gram491_leftRows.map Grid.ofRows
private theorem box12112_12_gram491_left_eq : splitChild? row12112Orientation.signs box12112_12_gram491_run0 0 0 2 3 (89566754312764) false = box12112_12_gram491_left := by decide +kernel

private def box12112_12_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram491_run0 0 0 2 3 (89566754312764) true).map Grid.toRows)
private def box12112_12_gram491_right : Option (Grid 12) := box12112_12_gram491_rightRows.map Grid.ofRows
private theorem box12112_12_gram491_right_eq : splitChild? row12112Orientation.signs box12112_12_gram491_run0 0 0 2 3 (89566754312764) true = box12112_12_gram491_right := by decide +kernel

private def box12112_12_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram491_left.bind (run row12112Orientation.signs 11 0x61946430403143214391421093629162613260322130))).map Grid.toRows)
private def box12112_12_gram492_run0 : Option (Grid 12) := box12112_12_gram492_run0Rows.map Grid.ofRows
private theorem box12112_12_gram492_run0_eq : (box12112_12_gram491_left.bind (run row12112Orientation.signs 11 0x61946430403143214391421093629162613260322130)) = box12112_12_gram492_run0 := by decide +kernel

private theorem box12112_12_gram492_run : box12112_12_gram491_left.bind (run row12112Orientation.signs 11 0x61946430403143214391421093629162613260322130) = box12112_12_gram492_run0 :=
  box12112_12_gram492_run0_eq

def box12112_12_gram492 : Tree 12 := .close 11 0x61946430403143214391421093629162613260322130
private theorem box12112_12_gram492_checked : box12112_12_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram492_run (by decide +kernel)

private def box12112_12_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram491_right.bind (run row12112Orientation.signs 10 0x3061619881969183936286328132613260322130))).map Grid.toRows)
private def box12112_12_gram493_run0 : Option (Grid 12) := box12112_12_gram493_run0Rows.map Grid.ofRows
private theorem box12112_12_gram493_run0_eq : (box12112_12_gram491_right.bind (run row12112Orientation.signs 10 0x3061619881969183936286328132613260322130)) = box12112_12_gram493_run0 := by decide +kernel

private theorem box12112_12_gram493_run : box12112_12_gram491_right.bind (run row12112Orientation.signs 10 0x3061619881969183936286328132613260322130) = box12112_12_gram493_run0 :=
  box12112_12_gram493_run0_eq

def box12112_12_gram493 : Tree 12 := .close 10 0x3061619881969183936286328132613260322130
private theorem box12112_12_gram493_checked : box12112_12_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram493_run (by decide +kernel)

def box12112_12_gram491 : Tree 12 := .split 8 0x86909071706376839183936290626032 2 3 (89566754312764) box12112_12_gram492 box12112_12_gram493
private theorem box12112_12_gram491_checked : box12112_12_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram487_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram491_run box12112_12_gram491_left_eq box12112_12_gram491_right_eq box12112_12_gram492_checked box12112_12_gram493_checked

def box12112_12_gram487 : Tree 12 := .split 4 0x9271728586328132 3 6 (50268882868830) box12112_12_gram488 box12112_12_gram491
private theorem box12112_12_gram487_checked : box12112_12_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram485_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram487_run box12112_12_gram487_left_eq box12112_12_gram487_right_eq box12112_12_gram488_checked box12112_12_gram491_checked

def box12112_12_gram485 : Tree 12 := .split 1 0x8673 2 8 (-132978308083090) box12112_12_gram486 box12112_12_gram487
private theorem box12112_12_gram485_checked : box12112_12_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram477_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram485_run box12112_12_gram485_left_eq box12112_12_gram485_right_eq box12112_12_gram486_checked box12112_12_gram487_checked

def box12112_12_gram477 : Tree 12 := .split 6 0x752151325120506365326032 3 6 (38275011048465) box12112_12_gram478 box12112_12_gram485
private theorem box12112_12_gram477_checked : box12112_12_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram477_run box12112_12_gram477_left_eq box12112_12_gram477_right_eq box12112_12_gram478_checked box12112_12_gram485_checked

private def box12112_12_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram476_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032))).map Grid.toRows)
private def box12112_12_gram494_run0 : Option (Grid 12) := box12112_12_gram494_run0Rows.map Grid.ofRows
private theorem box12112_12_gram494_run0_eq : (box12112_12_gram476_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032)) = box12112_12_gram494_run0 := by decide +kernel

private theorem box12112_12_gram494_run : box12112_12_gram476_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032) = box12112_12_gram494_run0 :=
  box12112_12_gram494_run0_eq

private def box12112_12_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram494_run0 0 0 3 6 (86250498329925) false).map Grid.toRows)
private def box12112_12_gram494_left : Option (Grid 12) := box12112_12_gram494_leftRows.map Grid.ofRows
private theorem box12112_12_gram494_left_eq : splitChild? row12112Orientation.signs box12112_12_gram494_run0 0 0 3 6 (86250498329925) false = box12112_12_gram494_left := by decide +kernel

private def box12112_12_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram494_run0 0 0 3 6 (86250498329925) true).map Grid.toRows)
private def box12112_12_gram494_right : Option (Grid 12) := box12112_12_gram494_rightRows.map Grid.ofRows
private theorem box12112_12_gram494_right_eq : splitChild? row12112Orientation.signs box12112_12_gram494_run0 0 0 3 6 (86250498329925) true = box12112_12_gram494_right := by decide +kernel

private def box12112_12_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram494_left.bind (run row12112Orientation.signs 2 0xb1626132))).map Grid.toRows)
private def box12112_12_gram495_run0 : Option (Grid 12) := box12112_12_gram495_run0Rows.map Grid.ofRows
private theorem box12112_12_gram495_run0_eq : (box12112_12_gram494_left.bind (run row12112Orientation.signs 2 0xb1626132)) = box12112_12_gram495_run0 := by decide +kernel

private theorem box12112_12_gram495_run : box12112_12_gram494_left.bind (run row12112Orientation.signs 2 0xb1626132) = box12112_12_gram495_run0 :=
  box12112_12_gram495_run0_eq

private def box12112_12_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram495_run0 0 0 2 8 (-132978308083090) false).map Grid.toRows)
private def box12112_12_gram495_left : Option (Grid 12) := box12112_12_gram495_leftRows.map Grid.ofRows
private theorem box12112_12_gram495_left_eq : splitChild? row12112Orientation.signs box12112_12_gram495_run0 0 0 2 8 (-132978308083090) false = box12112_12_gram495_left := by decide +kernel

private def box12112_12_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram495_run0 0 0 2 8 (-132978308083090) true).map Grid.toRows)
private def box12112_12_gram495_right : Option (Grid 12) := box12112_12_gram495_rightRows.map Grid.ofRows
private theorem box12112_12_gram495_right_eq : splitChild? row12112Orientation.signs box12112_12_gram495_run0 0 0 2 8 (-132978308083090) true = box12112_12_gram495_right := by decide +kernel

private def box12112_12_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram495_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram496_run0 : Option (Grid 12) := box12112_12_gram496_run0Rows.map Grid.ofRows
private theorem box12112_12_gram496_run0_eq : (box12112_12_gram495_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram496_run0 := by decide +kernel

private theorem box12112_12_gram496_run : box12112_12_gram495_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram496_run0 :=
  box12112_12_gram496_run0_eq

def box12112_12_gram496 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram496_checked : box12112_12_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram495_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram496_run (by decide +kernel)

private def box12112_12_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram495_right.bind (run row12112Orientation.signs 3 0x927191727285))).map Grid.toRows)
private def box12112_12_gram497_run0 : Option (Grid 12) := box12112_12_gram497_run0Rows.map Grid.ofRows
private theorem box12112_12_gram497_run0_eq : (box12112_12_gram495_right.bind (run row12112Orientation.signs 3 0x927191727285)) = box12112_12_gram497_run0 := by decide +kernel

private theorem box12112_12_gram497_run : box12112_12_gram495_right.bind (run row12112Orientation.signs 3 0x927191727285) = box12112_12_gram497_run0 :=
  box12112_12_gram497_run0_eq

private def box12112_12_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram497_run0 0 0 3 6 (74256626509560) false).map Grid.toRows)
private def box12112_12_gram497_left : Option (Grid 12) := box12112_12_gram497_leftRows.map Grid.ofRows
private theorem box12112_12_gram497_left_eq : splitChild? row12112Orientation.signs box12112_12_gram497_run0 0 0 3 6 (74256626509560) false = box12112_12_gram497_left := by decide +kernel

private def box12112_12_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram497_run0 0 0 3 6 (74256626509560) true).map Grid.toRows)
private def box12112_12_gram497_right : Option (Grid 12) := box12112_12_gram497_rightRows.map Grid.ofRows
private theorem box12112_12_gram497_right_eq : splitChild? row12112Orientation.signs box12112_12_gram497_run0 0 0 3 6 (74256626509560) true = box12112_12_gram497_right := by decide +kernel

private def box12112_12_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram497_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37240318690b263b37243919071b263706376838673936290626032))).map Grid.toRows)
private def box12112_12_gram498_run0 : Option (Grid 12) := box12112_12_gram498_run0Rows.map Grid.ofRows
private theorem box12112_12_gram498_run0_eq : (box12112_12_gram497_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37240318690b263b37243919071b263706376838673936290626032)) = box12112_12_gram498_run0 := by decide +kernel

private theorem box12112_12_gram498_run : box12112_12_gram497_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37240318690b263b37243919071b263706376838673936290626032) = box12112_12_gram498_run0 :=
  box12112_12_gram498_run0_eq

private def box12112_12_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram498_run0 0 0 2 3 (89566754312764) false).map Grid.toRows)
private def box12112_12_gram498_left : Option (Grid 12) := box12112_12_gram498_leftRows.map Grid.ofRows
private theorem box12112_12_gram498_left_eq : splitChild? row12112Orientation.signs box12112_12_gram498_run0 0 0 2 3 (89566754312764) false = box12112_12_gram498_left := by decide +kernel

private def box12112_12_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram498_run0 0 0 2 3 (89566754312764) true).map Grid.toRows)
private def box12112_12_gram498_right : Option (Grid 12) := box12112_12_gram498_rightRows.map Grid.ofRows
private theorem box12112_12_gram498_right_eq : splitChild? row12112Orientation.signs box12112_12_gram498_run0 0 0 2 3 (89566754312764) true = box12112_12_gram498_right := by decide +kernel

private def box12112_12_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram498_left.bind (run row12112Orientation.signs 28 0x21b7b1a4b263b372a152b432a2b14321b1a5b563b2634253b372b1724391546142107285a1947283b263b372916265326132513275212130))).map Grid.toRows)
private def box12112_12_gram499_run0 : Option (Grid 12) := box12112_12_gram499_run0Rows.map Grid.ofRows
private theorem box12112_12_gram499_run0_eq : (box12112_12_gram498_left.bind (run row12112Orientation.signs 28 0x21b7b1a4b263b372a152b432a2b14321b1a5b563b2634253b372b1724391546142107285a1947283b263b372916265326132513275212130)) = box12112_12_gram499_run0 := by decide +kernel

private theorem box12112_12_gram499_run : box12112_12_gram498_left.bind (run row12112Orientation.signs 28 0x21b7b1a4b263b372a152b432a2b14321b1a5b563b2634253b372b1724391546142107285a1947283b263b372916265326132513275212130) = box12112_12_gram499_run0 :=
  box12112_12_gram499_run0_eq

def box12112_12_gram499 : Tree 12 := .close 28 0x21b7b1a4b263b372a152b432a2b14321b1a5b563b2634253b372b1724391546142107285a1947283b263b372916265326132513275212130
private theorem box12112_12_gram499_checked : box12112_12_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram498_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram499_run (by decide +kernel)

private def box12112_12_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram498_right.bind (run row12112Orientation.signs 25 0x8310819680968193918393629062863281326132603292719071703186902130321092867283918371838632813260322130))).map Grid.toRows)
private def box12112_12_gram500_run0 : Option (Grid 12) := box12112_12_gram500_run0Rows.map Grid.ofRows
private theorem box12112_12_gram500_run0_eq : (box12112_12_gram498_right.bind (run row12112Orientation.signs 25 0x8310819680968193918393629062863281326132603292719071703186902130321092867283918371838632813260322130)) = box12112_12_gram500_run0 := by decide +kernel

private theorem box12112_12_gram500_run : box12112_12_gram498_right.bind (run row12112Orientation.signs 25 0x8310819680968193918393629062863281326132603292719071703186902130321092867283918371838632813260322130) = box12112_12_gram500_run0 :=
  box12112_12_gram500_run0_eq

def box12112_12_gram500 : Tree 12 := .close 25 0x8310819680968193918393629062863281326132603292719071703186902130321092867283918371838632813260322130
private theorem box12112_12_gram500_checked : box12112_12_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram498_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram500_run (by decide +kernel)

def box12112_12_gram498 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b37240318690b263b37243919071b263706376838673936290626032 2 3 (89566754312764) box12112_12_gram499 box12112_12_gram500
private theorem box12112_12_gram498_checked : box12112_12_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram497_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram498_run box12112_12_gram498_left_eq box12112_12_gram498_right_eq box12112_12_gram499_checked box12112_12_gram500_checked

private def box12112_12_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram497_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263936291626132))).map Grid.toRows)
private def box12112_12_gram501_run0 : Option (Grid 12) := box12112_12_gram501_run0Rows.map Grid.ofRows
private theorem box12112_12_gram501_run0_eq : (box12112_12_gram497_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263936291626132)) = box12112_12_gram501_run0 := by decide +kernel

private theorem box12112_12_gram501_run : box12112_12_gram497_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263936291626132) = box12112_12_gram501_run0 :=
  box12112_12_gram501_run0_eq

private def box12112_12_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram501_run0 0 0 2 3 (89566754312764) false).map Grid.toRows)
private def box12112_12_gram501_left : Option (Grid 12) := box12112_12_gram501_leftRows.map Grid.ofRows
private theorem box12112_12_gram501_left_eq : splitChild? row12112Orientation.signs box12112_12_gram501_run0 0 0 2 3 (89566754312764) false = box12112_12_gram501_left := by decide +kernel

private def box12112_12_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram501_run0 0 0 2 3 (89566754312764) true).map Grid.toRows)
private def box12112_12_gram501_right : Option (Grid 12) := box12112_12_gram501_rightRows.map Grid.ofRows
private theorem box12112_12_gram501_right_eq : splitChild? row12112Orientation.signs box12112_12_gram501_run0 0 0 2 3 (89566754312764) true = box12112_12_gram501_right := by decide +kernel

private def box12112_12_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram501_left.bind (run row12112Orientation.signs 29 0xb1a4b172a152b432a2b142b14351425154bab563b263b372b172b43243914210b1a5a1947283b563b263b3729362916265326132513292712130))).map Grid.toRows)
private def box12112_12_gram502_run0 : Option (Grid 12) := box12112_12_gram502_run0Rows.map Grid.ofRows
private theorem box12112_12_gram502_run0_eq : (box12112_12_gram501_left.bind (run row12112Orientation.signs 29 0xb1a4b172a152b432a2b142b14351425154bab563b263b372b172b43243914210b1a5a1947283b563b263b3729362916265326132513292712130)) = box12112_12_gram502_run0 := by decide +kernel

private theorem box12112_12_gram502_run : box12112_12_gram501_left.bind (run row12112Orientation.signs 29 0xb1a4b172a152b432a2b142b14351425154bab563b263b372b172b43243914210b1a5a1947283b563b263b3729362916265326132513292712130) = box12112_12_gram502_run0 :=
  box12112_12_gram502_run0_eq

def box12112_12_gram502 : Tree 12 := .close 29 0xb1a4b172a152b432a2b142b14351425154bab563b263b372b172b43243914210b1a5a1947283b563b263b3729362916265326132513292712130
private theorem box12112_12_gram502_checked : box12112_12_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram502_run (by decide +kernel)

private def box12112_12_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram501_right.bind (run row12112Orientation.signs 32 0x21b7b1a4b263b372a152b4325132a2b1425143212130421032107283b2635182b372b17281324391213032107285a194728391837183b2634253b372813275212130))).map Grid.toRows)
private def box12112_12_gram503_run0 : Option (Grid 12) := box12112_12_gram503_run0Rows.map Grid.ofRows
private theorem box12112_12_gram503_run0_eq : (box12112_12_gram501_right.bind (run row12112Orientation.signs 32 0x21b7b1a4b263b372a152b4325132a2b1425143212130421032107283b2635182b372b17281324391213032107285a194728391837183b2634253b372813275212130)) = box12112_12_gram503_run0 := by decide +kernel

private def box12112_12_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram503_run0.bind (run row12112Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box12112_12_gram503_run32 : Option (Grid 12) := box12112_12_gram503_run32Rows.map Grid.ofRows
private theorem box12112_12_gram503_run32_eq : (box12112_12_gram503_run0.bind (run row12112Orientation.signs 1 0x21b7)) = box12112_12_gram503_run32 := by decide +kernel

private theorem box12112_12_gram503_run : box12112_12_gram501_right.bind (run row12112Orientation.signs 33 0x21b7b1a4b263b372a152b4325132a2b1425143212130421032107283b2635182b372b17281324391213032107285a194728391837183b2634253b372813275212130) = box12112_12_gram503_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x21b7b1a4b263b372a152b4325132a2b1425143212130421032107283b2635182b372b17281324391213032107285a194728391837183b2634253b372813275212130 box12112_12_gram503_run0_eq (box12112_12_gram503_run32_eq)

def box12112_12_gram503 : Tree 12 := .close 33 0x21b7b1a4b263b372a152b4325132a2b1425143212130421032107283b2635182b372b17281324391213032107285a194728391837183b2634253b372813275212130
private theorem box12112_12_gram503_checked : box12112_12_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram503_run (by decide +kernel)

def box12112_12_gram501 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263936291626132 2 3 (89566754312764) box12112_12_gram502 box12112_12_gram503
private theorem box12112_12_gram501_checked : box12112_12_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram497_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram501_run box12112_12_gram501_left_eq box12112_12_gram501_right_eq box12112_12_gram502_checked box12112_12_gram503_checked

def box12112_12_gram497 : Tree 12 := .split 3 0x927191727285 3 6 (74256626509560) box12112_12_gram498 box12112_12_gram501
private theorem box12112_12_gram497_checked : box12112_12_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram495_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram497_run box12112_12_gram497_left_eq box12112_12_gram497_right_eq box12112_12_gram498_checked box12112_12_gram501_checked

def box12112_12_gram495 : Tree 12 := .split 2 0xb1626132 2 8 (-132978308083090) box12112_12_gram496 box12112_12_gram497
private theorem box12112_12_gram495_checked : box12112_12_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram495_run box12112_12_gram495_left_eq box12112_12_gram495_right_eq box12112_12_gram496_checked box12112_12_gram497_checked

private def box12112_12_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram494_right.bind (run row12112Orientation.signs 3 0x9271b120b063))).map Grid.toRows)
private def box12112_12_gram504_run0 : Option (Grid 12) := box12112_12_gram504_run0Rows.map Grid.ofRows
private theorem box12112_12_gram504_run0_eq : (box12112_12_gram494_right.bind (run row12112Orientation.signs 3 0x9271b120b063)) = box12112_12_gram504_run0 := by decide +kernel

private theorem box12112_12_gram504_run : box12112_12_gram494_right.bind (run row12112Orientation.signs 3 0x9271b120b063) = box12112_12_gram504_run0 :=
  box12112_12_gram504_run0_eq

private def box12112_12_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram504_run0 0 0 2 8 (-132978308083090) false).map Grid.toRows)
private def box12112_12_gram504_left : Option (Grid 12) := box12112_12_gram504_leftRows.map Grid.ofRows
private theorem box12112_12_gram504_left_eq : splitChild? row12112Orientation.signs box12112_12_gram504_run0 0 0 2 8 (-132978308083090) false = box12112_12_gram504_left := by decide +kernel

private def box12112_12_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram504_run0 0 0 2 8 (-132978308083090) true).map Grid.toRows)
private def box12112_12_gram504_right : Option (Grid 12) := box12112_12_gram504_rightRows.map Grid.ofRows
private theorem box12112_12_gram504_right_eq : splitChild? row12112Orientation.signs box12112_12_gram504_run0 0 0 2 8 (-132978308083090) true = box12112_12_gram504_right := by decide +kernel

private def box12112_12_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram504_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram505_run0 : Option (Grid 12) := box12112_12_gram505_run0Rows.map Grid.ofRows
private theorem box12112_12_gram505_run0_eq : (box12112_12_gram504_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram505_run0 := by decide +kernel

private theorem box12112_12_gram505_run : box12112_12_gram504_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram505_run0 :=
  box12112_12_gram505_run0_eq

def box12112_12_gram505 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram505_checked : box12112_12_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram504_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram505_run (by decide +kernel)

private def box12112_12_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram504_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_12_gram506_run0 : Option (Grid 12) := box12112_12_gram506_run0Rows.map Grid.ofRows
private theorem box12112_12_gram506_run0_eq : (box12112_12_gram504_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_12_gram506_run0 := by decide +kernel

private theorem box12112_12_gram506_run : box12112_12_gram504_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_12_gram506_run0 :=
  box12112_12_gram506_run0_eq

private def box12112_12_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram506_run0 0 0 3 6 (98244370150290) false).map Grid.toRows)
private def box12112_12_gram506_left : Option (Grid 12) := box12112_12_gram506_leftRows.map Grid.ofRows
private theorem box12112_12_gram506_left_eq : splitChild? row12112Orientation.signs box12112_12_gram506_run0 0 0 3 6 (98244370150290) false = box12112_12_gram506_left := by decide +kernel

private def box12112_12_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram506_run0 0 0 3 6 (98244370150290) true).map Grid.toRows)
private def box12112_12_gram506_right : Option (Grid 12) := box12112_12_gram506_rightRows.map Grid.ofRows
private theorem box12112_12_gram506_right_eq : splitChild? row12112Orientation.signs box12112_12_gram506_run0 0 0 3 6 (98244370150290) true = box12112_12_gram506_right := by decide +kernel

private def box12112_12_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram506_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292717683b26391626132))).map Grid.toRows)
private def box12112_12_gram507_run0 : Option (Grid 12) := box12112_12_gram507_run0Rows.map Grid.ofRows
private theorem box12112_12_gram507_run0_eq : (box12112_12_gram506_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292717683b26391626132)) = box12112_12_gram507_run0 := by decide +kernel

private theorem box12112_12_gram507_run : box12112_12_gram506_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292717683b26391626132) = box12112_12_gram507_run0 :=
  box12112_12_gram507_run0_eq

private def box12112_12_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram507_run0 0 0 2 3 (89566754312764) false).map Grid.toRows)
private def box12112_12_gram507_left : Option (Grid 12) := box12112_12_gram507_leftRows.map Grid.ofRows
private theorem box12112_12_gram507_left_eq : splitChild? row12112Orientation.signs box12112_12_gram507_run0 0 0 2 3 (89566754312764) false = box12112_12_gram507_left := by decide +kernel

private def box12112_12_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram507_run0 0 0 2 3 (89566754312764) true).map Grid.toRows)
private def box12112_12_gram507_right : Option (Grid 12) := box12112_12_gram507_rightRows.map Grid.ofRows
private theorem box12112_12_gram507_right_eq : splitChild? row12112Orientation.signs box12112_12_gram507_run0 0 0 2 3 (89566754312764) true = box12112_12_gram507_right := by decide +kernel

private def box12112_12_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram507_left.bind (run row12112Orientation.signs 32 0xb142b43242b1425151bab1a4b563b263b372b172a152b432a2b143914210b1a57285a1947283b5637563b263b372b172b3629362916265326132513292712130))).map Grid.toRows)
private def box12112_12_gram508_run0 : Option (Grid 12) := box12112_12_gram508_run0Rows.map Grid.ofRows
private theorem box12112_12_gram508_run0_eq : (box12112_12_gram507_left.bind (run row12112Orientation.signs 32 0xb142b43242b1425151bab1a4b563b263b372b172a152b432a2b143914210b1a57285a1947283b5637563b263b372b172b3629362916265326132513292712130)) = box12112_12_gram508_run0 := by decide +kernel

private theorem box12112_12_gram508_run : box12112_12_gram507_left.bind (run row12112Orientation.signs 32 0xb142b43242b1425151bab1a4b563b263b372b172a152b432a2b143914210b1a57285a1947283b5637563b263b372b172b3629362916265326132513292712130) = box12112_12_gram508_run0 :=
  box12112_12_gram508_run0_eq

def box12112_12_gram508 : Tree 12 := .close 32 0xb142b43242b1425151bab1a4b563b263b372b172a152b432a2b143914210b1a57285a1947283b5637563b263b372b172b3629362916265326132513292712130
private theorem box12112_12_gram508_checked : box12112_12_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram507_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram508_run (by decide +kernel)

private def box12112_12_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram507_right.bind (run row12112Orientation.signs 32 0xb194b463b972b372b172b962b43242b192716451435142519780321054ba728572837183b563b263706376b25182b372b172b362916290626532b4328132613251326032907175214321213042103210728572837183b26370634253b36291628132603275212130))).map Grid.toRows)
private def box12112_12_gram509_run0 : Option (Grid 12) := box12112_12_gram509_run0Rows.map Grid.ofRows
private theorem box12112_12_gram509_run0_eq : (box12112_12_gram507_right.bind (run row12112Orientation.signs 32 0xb194b463b972b372b172b962b43242b192716451435142519780321054ba728572837183b563b263706376b25182b372b172b362916290626532b4328132613251326032907175214321213042103210728572837183b26370634253b36291628132603275212130)) = box12112_12_gram509_run0 := by decide +kernel

private def box12112_12_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram509_run0.bind (run row12112Orientation.signs 20 0xb194b463b972b372b172b962b43242b192716451435142519780321054ba728572837183b563b263))).map Grid.toRows)
private def box12112_12_gram509_run32 : Option (Grid 12) := box12112_12_gram509_run32Rows.map Grid.ofRows
private theorem box12112_12_gram509_run32_eq : (box12112_12_gram509_run0.bind (run row12112Orientation.signs 20 0xb194b463b972b372b172b962b43242b192716451435142519780321054ba728572837183b563b263)) = box12112_12_gram509_run32 := by decide +kernel

private theorem box12112_12_gram509_run : box12112_12_gram507_right.bind (run row12112Orientation.signs 52 0xb194b463b972b372b172b962b43242b192716451435142519780321054ba728572837183b563b263706376b25182b372b172b362916290626532b4328132613251326032907175214321213042103210728572837183b26370634253b36291628132603275212130) = box12112_12_gram509_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb194b463b972b372b172b962b43242b192716451435142519780321054ba728572837183b563b263706376b25182b372b172b362916290626532b4328132613251326032907175214321213042103210728572837183b26370634253b36291628132603275212130 box12112_12_gram509_run0_eq (box12112_12_gram509_run32_eq)

def box12112_12_gram509 : Tree 12 := .close 52 0xb194b463b972b372b172b962b43242b192716451435142519780321054ba728572837183b563b263706376b25182b372b172b362916290626532b4328132613251326032907175214321213042103210728572837183b26370634253b36291628132603275212130
private theorem box12112_12_gram509_checked : box12112_12_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram507_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram509_run (by decide +kernel)

def box12112_12_gram507 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292717683b26391626132 2 3 (89566754312764) box12112_12_gram508 box12112_12_gram509
private theorem box12112_12_gram507_checked : box12112_12_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram507_run box12112_12_gram507_left_eq box12112_12_gram507_right_eq box12112_12_gram508_checked box12112_12_gram509_checked

private def box12112_12_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram506_right.bind (run row12112Orientation.signs 22 0x4031b263b372b3624391b263b372b3629362927172857563b2637263b372b362a1947683b263916265326132))).map Grid.toRows)
private def box12112_12_gram510_run0 : Option (Grid 12) := box12112_12_gram510_run0Rows.map Grid.ofRows
private theorem box12112_12_gram510_run0_eq : (box12112_12_gram506_right.bind (run row12112Orientation.signs 22 0x4031b263b372b3624391b263b372b3629362927172857563b2637263b372b362a1947683b263916265326132)) = box12112_12_gram510_run0 := by decide +kernel

private theorem box12112_12_gram510_run : box12112_12_gram506_right.bind (run row12112Orientation.signs 22 0x4031b263b372b3624391b263b372b3629362927172857563b2637263b372b362a1947683b263916265326132) = box12112_12_gram510_run0 :=
  box12112_12_gram510_run0_eq

private def box12112_12_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram510_run0 0 0 2 3 (89566754312764) false).map Grid.toRows)
private def box12112_12_gram510_left : Option (Grid 12) := box12112_12_gram510_leftRows.map Grid.ofRows
private theorem box12112_12_gram510_left_eq : splitChild? row12112Orientation.signs box12112_12_gram510_run0 0 0 2 3 (89566754312764) false = box12112_12_gram510_left := by decide +kernel

private def box12112_12_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram510_run0 0 0 2 3 (89566754312764) true).map Grid.toRows)
private def box12112_12_gram510_right : Option (Grid 12) := box12112_12_gram510_rightRows.map Grid.ofRows
private theorem box12112_12_gram510_right_eq : splitChild? row12112Orientation.signs box12112_12_gram510_run0 0 0 2 3 (89566754312764) true = box12112_12_gram510_right := by decide +kernel

private def box12112_12_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram510_left.bind (run row12112Orientation.signs 15 0xb1a4b172a152b43243214210a2b8a8b5b873b563b263b372b36251322130))).map Grid.toRows)
private def box12112_12_gram511_run0 : Option (Grid 12) := box12112_12_gram511_run0Rows.map Grid.ofRows
private theorem box12112_12_gram511_run0_eq : (box12112_12_gram510_left.bind (run row12112Orientation.signs 15 0xb1a4b172a152b43243214210a2b8a8b5b873b563b263b372b36251322130)) = box12112_12_gram511_run0 := by decide +kernel

private theorem box12112_12_gram511_run : box12112_12_gram510_left.bind (run row12112Orientation.signs 15 0xb1a4b172a152b43243214210a2b8a8b5b873b563b263b372b36251322130) = box12112_12_gram511_run0 :=
  box12112_12_gram511_run0_eq

def box12112_12_gram511 : Tree 12 := .close 15 0xb1a4b172a152b43243214210a2b8a8b5b873b563b263b372b36251322130
private theorem box12112_12_gram511_checked : box12112_12_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram510_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram511_run (by decide +kernel)

private def box12112_12_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram510_right.bind (run row12112Orientation.signs 32 0x9174916474b2613242b16451b421742174ba54bab19474837283b563b263b972b372b172b962b3626532b432513284919271a721432121304210321072837183b2634253b372b3629162813261322130))).map Grid.toRows)
private def box12112_12_gram512_run0 : Option (Grid 12) := box12112_12_gram512_run0Rows.map Grid.ofRows
private theorem box12112_12_gram512_run0_eq : (box12112_12_gram510_right.bind (run row12112Orientation.signs 32 0x9174916474b2613242b16451b421742174ba54bab19474837283b563b263b972b372b172b962b3626532b432513284919271a721432121304210321072837183b2634253b372b3629162813261322130)) = box12112_12_gram512_run0 := by decide +kernel

private def box12112_12_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram512_run0.bind (run row12112Orientation.signs 8 0x9174916474b2613242b16451b4217421))).map Grid.toRows)
private def box12112_12_gram512_run32 : Option (Grid 12) := box12112_12_gram512_run32Rows.map Grid.ofRows
private theorem box12112_12_gram512_run32_eq : (box12112_12_gram512_run0.bind (run row12112Orientation.signs 8 0x9174916474b2613242b16451b4217421)) = box12112_12_gram512_run32 := by decide +kernel

private theorem box12112_12_gram512_run : box12112_12_gram510_right.bind (run row12112Orientation.signs 40 0x9174916474b2613242b16451b421742174ba54bab19474837283b563b263b972b372b172b962b3626532b432513284919271a721432121304210321072837183b2634253b372b3629162813261322130) = box12112_12_gram512_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x9174916474b2613242b16451b421742174ba54bab19474837283b563b263b972b372b172b962b3626532b432513284919271a721432121304210321072837183b2634253b372b3629162813261322130 box12112_12_gram512_run0_eq (box12112_12_gram512_run32_eq)

def box12112_12_gram512 : Tree 12 := .close 40 0x9174916474b2613242b16451b421742174ba54bab19474837283b563b263b972b372b172b962b3626532b432513284919271a721432121304210321072837183b2634253b372b3629162813261322130
private theorem box12112_12_gram512_checked : box12112_12_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram510_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram512_run (by decide +kernel)

def box12112_12_gram510 : Tree 12 := .split 22 0x4031b263b372b3624391b263b372b3629362927172857563b2637263b372b362a1947683b263916265326132 2 3 (89566754312764) box12112_12_gram511 box12112_12_gram512
private theorem box12112_12_gram510_checked : box12112_12_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram506_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram510_run box12112_12_gram510_left_eq box12112_12_gram510_right_eq box12112_12_gram511_checked box12112_12_gram512_checked

def box12112_12_gram506 : Tree 12 := .split 1 0x7285 3 6 (98244370150290) box12112_12_gram507 box12112_12_gram510
private theorem box12112_12_gram506_checked : box12112_12_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram504_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram506_run box12112_12_gram506_left_eq box12112_12_gram506_right_eq box12112_12_gram507_checked box12112_12_gram510_checked

def box12112_12_gram504 : Tree 12 := .split 3 0x9271b120b063 2 8 (-132978308083090) box12112_12_gram505 box12112_12_gram506
private theorem box12112_12_gram504_checked : box12112_12_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram504_run box12112_12_gram504_left_eq box12112_12_gram504_right_eq box12112_12_gram505_checked box12112_12_gram506_checked

def box12112_12_gram494 : Tree 12 := .split 8 0x75217285752151325120506365326032 3 6 (86250498329925) box12112_12_gram495 box12112_12_gram504
private theorem box12112_12_gram494_checked : box12112_12_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram494_run box12112_12_gram494_left_eq box12112_12_gram494_right_eq box12112_12_gram495_checked box12112_12_gram504_checked

def box12112_12_gram476 : Tree 12 := .split 15 0x728332102130321021303210213061203210425365826032823172302130 3 6 (62262754689195) box12112_12_gram477 box12112_12_gram494
theorem box12112_12_gram476_checked : box12112_12_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram366_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram476_run box12112_12_gram476_left_eq box12112_12_gram476_right_eq box12112_12_gram477_checked box12112_12_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
