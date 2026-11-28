module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram784_left.bind (run row12112Orientation.signs 6 0x513250635162653261326032))).map Grid.toRows)
private def box12112_30_gram785_run0 : Option (Grid 12) := box12112_30_gram785_run0Rows.map Grid.ofRows
private theorem box12112_30_gram785_run0_eq : (box12112_30_gram784_left.bind (run row12112Orientation.signs 6 0x513250635162653261326032)) = box12112_30_gram785_run0 := by decide +kernel

private theorem box12112_30_gram785_run : box12112_30_gram784_left.bind (run row12112Orientation.signs 6 0x513250635162653261326032) = box12112_30_gram785_run0 :=
  box12112_30_gram785_run0_eq

private def box12112_30_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram785_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
private def box12112_30_gram785_left : Option (Grid 12) := box12112_30_gram785_leftRows.map Grid.ofRows
private theorem box12112_30_gram785_left_eq : splitChild? row12112Orientation.signs box12112_30_gram785_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram785_left := by decide +kernel

private def box12112_30_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram785_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
private def box12112_30_gram785_right : Option (Grid 12) := box12112_30_gram785_rightRows.map Grid.ofRows
private theorem box12112_30_gram785_right_eq : splitChild? row12112Orientation.signs box12112_30_gram785_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram785_right := by decide +kernel

private def box12112_30_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram785_left.bind (run row12112Orientation.signs 19 0xb3877285b873b3727521b3877285b873b263b3727521b387b863b263b387a2857283b8328632))).map Grid.toRows)
private def box12112_30_gram786_run0 : Option (Grid 12) := box12112_30_gram786_run0Rows.map Grid.ofRows
private theorem box12112_30_gram786_run0_eq : (box12112_30_gram785_left.bind (run row12112Orientation.signs 19 0xb3877285b873b3727521b3877285b873b263b3727521b387b863b263b387a2857283b8328632)) = box12112_30_gram786_run0 := by decide +kernel

private theorem box12112_30_gram786_run : box12112_30_gram785_left.bind (run row12112Orientation.signs 19 0xb3877285b873b3727521b3877285b873b263b3727521b387b863b263b387a2857283b8328632) = box12112_30_gram786_run0 :=
  box12112_30_gram786_run0_eq

private def box12112_30_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram786_run0 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram786_left : Option (Grid 12) := box12112_30_gram786_leftRows.map Grid.ofRows
private theorem box12112_30_gram786_left_eq : splitChild? row12112Orientation.signs box12112_30_gram786_run0 0 0 2 3 (65741698045356) false = box12112_30_gram786_left := by decide +kernel

private def box12112_30_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram786_run0 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram786_right : Option (Grid 12) := box12112_30_gram786_rightRows.map Grid.ofRows
private theorem box12112_30_gram786_right_eq : splitChild? row12112Orientation.signs box12112_30_gram786_run0 0 0 2 3 (65741698045356) true = box12112_30_gram786_right := by decide +kernel

private def box12112_30_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram786_left.bind (run row12112Orientation.signs 32 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362703284914391907190314031a721752186909286728591838673b263936276326532813251327032439192719071823190317521b3879286728591837183b87386735382b3729362863276328132703292718231752192867285a1947283918371838673b2639362815280528632763275328132613251326032503292712130))).map Grid.toRows)
private def box12112_30_gram787_run0 : Option (Grid 12) := box12112_30_gram787_run0Rows.map Grid.ofRows
private theorem box12112_30_gram787_run0_eq : (box12112_30_gram786_left.bind (run row12112Orientation.signs 32 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362703284914391907190314031a721752186909286728591838673b263936276326532813251327032439192719071823190317521b3879286728591837183b87386735382b3729362863276328132703292718231752192867285a1947283918371838673b2639362815280528632763275328132613251326032503292712130)) = box12112_30_gram787_run0 := by decide +kernel

private def box12112_30_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram787_run0.bind (run row12112Orientation.signs 32 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362703284914391907190314031a721752186909286728591838673b263936276326532813251327032439192719071823190317521b3879286728591837183b873))).map Grid.toRows)
private def box12112_30_gram787_run32 : Option (Grid 12) := box12112_30_gram787_run32Rows.map Grid.ofRows
private theorem box12112_30_gram787_run32_eq : (box12112_30_gram787_run0.bind (run row12112Orientation.signs 32 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362703284914391907190314031a721752186909286728591838673b263936276326532813251327032439192719071823190317521b3879286728591837183b873)) = box12112_30_gram787_run32 := by decide +kernel

private def box12112_30_gram787_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram787_run32.bind (run row12112Orientation.signs 32 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362))).map Grid.toRows)
private def box12112_30_gram787_run64 : Option (Grid 12) := box12112_30_gram787_run64Rows.map Grid.ofRows
private theorem box12112_30_gram787_run64_eq : (box12112_30_gram787_run32.bind (run row12112Orientation.signs 32 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362)) = box12112_30_gram787_run64 := by decide +kernel

private def box12112_30_gram787_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram787_run64.bind (run row12112Orientation.signs 32 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372))).map Grid.toRows)
private def box12112_30_gram787_run96 : Option (Grid 12) := box12112_30_gram787_run96Rows.map Grid.ofRows
private theorem box12112_30_gram787_run96_eq : (box12112_30_gram787_run64.bind (run row12112Orientation.signs 32 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372)) = box12112_30_gram787_run96 := by decide +kernel

private def box12112_30_gram787_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram787_run96.bind (run row12112Orientation.signs 9 0x51ba51b4b5a4a194a9649183b5635463a653))).map Grid.toRows)
private def box12112_30_gram787_run128 : Option (Grid 12) := box12112_30_gram787_run128Rows.map Grid.ofRows
private theorem box12112_30_gram787_run128_eq : (box12112_30_gram787_run96.bind (run row12112Orientation.signs 9 0x51ba51b4b5a4a194a9649183b5635463a653)) = box12112_30_gram787_run128 := by decide +kernel

private theorem box12112_30_gram787_run : box12112_30_gram786_left.bind (run row12112Orientation.signs 137 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362703284914391907190314031a721752186909286728591838673b263936276326532813251327032439192719071823190317521b3879286728591837183b87386735382b3729362863276328132703292718231752192867285a1947283918371838673b2639362815280528632763275328132613251326032503292712130) = box12112_30_gram787_run128 :=
  run_from_eq row12112Orientation.signs 32 105 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362703284914391907190314031a721752186909286728591838673b263936276326532813251327032439192719071823190317521b3879286728591837183b87386735382b3729362863276328132703292718231752192867285a1947283918371838673b2639362815280528632763275328132613251326032503292712130 box12112_30_gram787_run0_eq (run_from_eq row12112Orientation.signs 32 73 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362703284914391907190314031a721752186909286728591838673b263936276326532813251327032439192719071823190317521b3879286728591837183b873 box12112_30_gram787_run32_eq (run_from_eq row12112Orientation.signs 32 41 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362 box12112_30_gram787_run64_eq (run_from_eq row12112Orientation.signs 32 9 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372 box12112_30_gram787_run96_eq (box12112_30_gram787_run128_eq))))

def box12112_30_gram787 : Tree 12 := .close 137 0x51ba51b4b5a4a194a9649183b5635463a653b372b172a1729362b342b142a632b43264324271a3214321421074ba54ba9286b563b2634263a253b372b172b4324031a32143218690421042969286b263b372648192719071a3414031a721432186904210a3b742969286908672859183b2635382b37293629271907182314031869064809286728591837183b263b3729362703284914391907190314031a721752186909286728591838673b263936276326532813251327032439192719071823190317521b3879286728591837183b87386735382b3729362863276328132703292718231752192867285a1947283918371838673b2639362815280528632763275328132613251326032503292712130
private theorem box12112_30_gram787_checked : box12112_30_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram786_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram787_run (by decide +kernel)

private def box12112_30_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram786_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram788_run0 : Option (Grid 12) := box12112_30_gram788_run0Rows.map Grid.ofRows
private theorem box12112_30_gram788_run0_eq : (box12112_30_gram786_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram788_run0 := by decide +kernel

private theorem box12112_30_gram788_run : box12112_30_gram786_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram788_run0 :=
  box12112_30_gram788_run0_eq

def box12112_30_gram788 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram788_checked : box12112_30_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram786_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram788_run (by decide +kernel)

def box12112_30_gram786 : Tree 12 := .split 19 0xb3877285b873b3727521b3877285b873b263b3727521b387b863b263b387a2857283b8328632 2 3 (65741698045356) box12112_30_gram787 box12112_30_gram788
private theorem box12112_30_gram786_checked : box12112_30_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram785_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram786_run box12112_30_gram786_left_eq box12112_30_gram786_right_eq box12112_30_gram787_checked box12112_30_gram788_checked

private theorem box12112_30_gram789_run : box12112_30_gram785_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram785_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram785_right

private def box12112_30_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram785_right 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram789_left : Option (Grid 12) := box12112_30_gram789_leftRows.map Grid.ofRows
private theorem box12112_30_gram789_left_eq : splitChild? row12112Orientation.signs box12112_30_gram785_right 0 0 2 3 (65741698045356) false = box12112_30_gram789_left := by decide +kernel

private def box12112_30_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram785_right 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram789_right : Option (Grid 12) := box12112_30_gram789_rightRows.map Grid.ofRows
private theorem box12112_30_gram789_right_eq : splitChild? row12112Orientation.signs box12112_30_gram785_right 0 0 2 3 (65741698045356) true = box12112_30_gram789_right := by decide +kernel

private def box12112_30_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram789_left.bind (run row12112Orientation.signs 9 0x72857521728575217283b162813251322130))).map Grid.toRows)
private def box12112_30_gram790_run0 : Option (Grid 12) := box12112_30_gram790_run0Rows.map Grid.ofRows
private theorem box12112_30_gram790_run0_eq : (box12112_30_gram789_left.bind (run row12112Orientation.signs 9 0x72857521728575217283b162813251322130)) = box12112_30_gram790_run0 := by decide +kernel

private theorem box12112_30_gram790_run : box12112_30_gram789_left.bind (run row12112Orientation.signs 9 0x72857521728575217283b162813251322130) = box12112_30_gram790_run0 :=
  box12112_30_gram790_run0_eq

private def box12112_30_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram790_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram790_left : Option (Grid 12) := box12112_30_gram790_leftRows.map Grid.ofRows
private theorem box12112_30_gram790_left_eq : splitChild? row12112Orientation.signs box12112_30_gram790_run0 0 0 3 6 (33540154705774) false = box12112_30_gram790_left := by decide +kernel

private def box12112_30_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram790_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram790_right : Option (Grid 12) := box12112_30_gram790_rightRows.map Grid.ofRows
private theorem box12112_30_gram790_right_eq : splitChild? row12112Orientation.signs box12112_30_gram790_run0 0 0 3 6 (33540154705774) true = box12112_30_gram790_right := by decide +kernel

private def box12112_30_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram790_left.bind (run row12112Orientation.signs 5 0x93629271918393629271))).map Grid.toRows)
private def box12112_30_gram791_run0 : Option (Grid 12) := box12112_30_gram791_run0Rows.map Grid.ofRows
private theorem box12112_30_gram791_run0_eq : (box12112_30_gram790_left.bind (run row12112Orientation.signs 5 0x93629271918393629271)) = box12112_30_gram791_run0 := by decide +kernel

private theorem box12112_30_gram791_run : box12112_30_gram790_left.bind (run row12112Orientation.signs 5 0x93629271918393629271) = box12112_30_gram791_run0 :=
  box12112_30_gram791_run0_eq

private def box12112_30_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram791_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram791_left : Option (Grid 12) := box12112_30_gram791_leftRows.map Grid.ofRows
private theorem box12112_30_gram791_left_eq : splitChild? row12112Orientation.signs box12112_30_gram791_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram791_left := by decide +kernel

private def box12112_30_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram791_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram791_right : Option (Grid 12) := box12112_30_gram791_rightRows.map Grid.ofRows
private theorem box12112_30_gram791_right_eq : splitChild? row12112Orientation.signs box12112_30_gram791_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram791_right := by decide +kernel

private def box12112_30_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram791_left.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b3729362713292717285713275217285b2637521a19472839183718381528132))).map Grid.toRows)
private def box12112_30_gram792_run0 : Option (Grid 12) := box12112_30_gram792_run0Rows.map Grid.ofRows
private theorem box12112_30_gram792_run0_eq : (box12112_30_gram791_left.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b3729362713292717285713275217285b2637521a19472839183718381528132)) = box12112_30_gram792_run0 := by decide +kernel

private theorem box12112_30_gram792_run : box12112_30_gram791_left.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b3729362713292717285713275217285b2637521a19472839183718381528132) = box12112_30_gram792_run0 :=
  box12112_30_gram792_run0_eq

private def box12112_30_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram792_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram792_left : Option (Grid 12) := box12112_30_gram792_leftRows.map Grid.ofRows
private theorem box12112_30_gram792_left_eq : splitChild? row12112Orientation.signs box12112_30_gram792_run0 0 0 2 3 (59764143696730) false = box12112_30_gram792_left := by decide +kernel

private def box12112_30_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram792_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram792_right : Option (Grid 12) := box12112_30_gram792_rightRows.map Grid.ofRows
private theorem box12112_30_gram792_right_eq : splitChild? row12112Orientation.signs box12112_30_gram792_run0 0 0 2 3 (59764143696730) true = box12112_30_gram792_right := by decide +kernel

private def box12112_30_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram792_left.bind (run row12112Orientation.signs 31 0xb142b432b13242b1425154ba51bab1a5b563b263b372a152b432b132a2b14391b3214210b1a572839183b563b263b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram793_run0 : Option (Grid 12) := box12112_30_gram793_run0Rows.map Grid.ofRows
private theorem box12112_30_gram793_run0_eq : (box12112_30_gram792_left.bind (run row12112Orientation.signs 31 0xb142b432b13242b1425154ba51bab1a5b563b263b372a152b432b132a2b14391b3214210b1a572839183b563b263b37293626532b1328132513292712130)) = box12112_30_gram793_run0 := by decide +kernel

private theorem box12112_30_gram793_run : box12112_30_gram792_left.bind (run row12112Orientation.signs 31 0xb142b432b13242b1425154ba51bab1a5b563b263b372a152b432b132a2b14391b3214210b1a572839183b563b263b37293626532b1328132513292712130) = box12112_30_gram793_run0 :=
  box12112_30_gram793_run0_eq

def box12112_30_gram793 : Tree 12 := .close 31 0xb142b432b13242b1425154ba51bab1a5b563b263b372a152b432b132a2b14391b3214210b1a572839183b563b263b37293626532b1328132513292712130
private theorem box12112_30_gram793_checked : box12112_30_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram792_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram793_run (by decide +kernel)

private def box12112_30_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram792_right.bind (run row12112Orientation.signs 16 0x61946491645154bab432439142109183b5634253936265328132613251322130))).map Grid.toRows)
private def box12112_30_gram794_run0 : Option (Grid 12) := box12112_30_gram794_run0Rows.map Grid.ofRows
private theorem box12112_30_gram794_run0_eq : (box12112_30_gram792_right.bind (run row12112Orientation.signs 16 0x61946491645154bab432439142109183b5634253936265328132613251322130)) = box12112_30_gram794_run0 := by decide +kernel

private theorem box12112_30_gram794_run : box12112_30_gram792_right.bind (run row12112Orientation.signs 16 0x61946491645154bab432439142109183b5634253936265328132613251322130) = box12112_30_gram794_run0 :=
  box12112_30_gram794_run0_eq

def box12112_30_gram794 : Tree 12 := .close 16 0x61946491645154bab432439142109183b5634253936265328132613251322130
private theorem box12112_30_gram794_checked : box12112_30_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram792_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram794_run (by decide +kernel)

def box12112_30_gram792 : Tree 12 := .split 31 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b3729362713292717285713275217285b2637521a19472839183718381528132 2 3 (59764143696730) box12112_30_gram793 box12112_30_gram794
private theorem box12112_30_gram792_checked : box12112_30_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram791_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram792_run box12112_30_gram792_left_eq box12112_30_gram792_right_eq box12112_30_gram793_checked box12112_30_gram794_checked

private theorem box12112_30_gram795_run : box12112_30_gram791_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram791_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram791_right

private def box12112_30_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram791_right 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram795_left : Option (Grid 12) := box12112_30_gram795_leftRows.map Grid.ofRows
private theorem box12112_30_gram795_left_eq : splitChild? row12112Orientation.signs box12112_30_gram791_right 0 0 2 3 (59764143696730) false = box12112_30_gram795_left := by decide +kernel

private def box12112_30_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram791_right 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram795_right : Option (Grid 12) := box12112_30_gram795_rightRows.map Grid.ofRows
private theorem box12112_30_gram795_right_eq : splitChild? row12112Orientation.signs box12112_30_gram791_right 0 0 2 3 (59764143696730) true = box12112_30_gram795_right := by decide +kernel

private def box12112_30_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram795_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271325132a19472839183b26353829362653281322130))).map Grid.toRows)
private def box12112_30_gram796_run0 : Option (Grid 12) := box12112_30_gram796_run0Rows.map Grid.ofRows
private theorem box12112_30_gram796_run0_eq : (box12112_30_gram795_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271325132a19472839183b26353829362653281322130)) = box12112_30_gram796_run0 := by decide +kernel

private theorem box12112_30_gram796_run : box12112_30_gram795_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271325132a19472839183b26353829362653281322130) = box12112_30_gram796_run0 :=
  box12112_30_gram796_run0_eq

def box12112_30_gram796 : Tree 12 := .close 16 0x21b7b1a5b563b263b37271325132a19472839183b26353829362653281322130
private theorem box12112_30_gram796_checked : box12112_30_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram795_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram796_run (by decide +kernel)

private def box12112_30_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram795_right.bind (run row12112Orientation.signs 32 0x619464b3b463b372b43264818431432142104285b263b37286328132546140317283b26386528152653251324391728591835382936281326132927175212130))).map Grid.toRows)
private def box12112_30_gram797_run0 : Option (Grid 12) := box12112_30_gram797_run0Rows.map Grid.ofRows
private theorem box12112_30_gram797_run0_eq : (box12112_30_gram795_right.bind (run row12112Orientation.signs 32 0x619464b3b463b372b43264818431432142104285b263b37286328132546140317283b26386528152653251324391728591835382936281326132927175212130)) = box12112_30_gram797_run0 := by decide +kernel

private theorem box12112_30_gram797_run : box12112_30_gram795_right.bind (run row12112Orientation.signs 32 0x619464b3b463b372b43264818431432142104285b263b37286328132546140317283b26386528152653251324391728591835382936281326132927175212130) = box12112_30_gram797_run0 :=
  box12112_30_gram797_run0_eq

def box12112_30_gram797 : Tree 12 := .close 32 0x619464b3b463b372b43264818431432142104285b263b37286328132546140317283b26386528152653251324391728591835382936281326132927175212130
private theorem box12112_30_gram797_checked : box12112_30_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram795_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram797_run (by decide +kernel)

def box12112_30_gram795 : Tree 12 := .split 0 0x0 2 3 (59764143696730) box12112_30_gram796 box12112_30_gram797
private theorem box12112_30_gram795_checked : box12112_30_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram791_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram795_run box12112_30_gram795_left_eq box12112_30_gram795_right_eq box12112_30_gram796_checked box12112_30_gram797_checked

def box12112_30_gram791 : Tree 12 := .split 5 0x93629271918393629271 2 8 (-130922616308686) box12112_30_gram792 box12112_30_gram795
private theorem box12112_30_gram791_checked : box12112_30_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram790_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram791_run box12112_30_gram791_left_eq box12112_30_gram791_right_eq box12112_30_gram792_checked box12112_30_gram795_checked

private theorem box12112_30_gram798_run : box12112_30_gram790_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram790_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram790_right

private def box12112_30_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram790_right 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram798_left : Option (Grid 12) := box12112_30_gram798_leftRows.map Grid.ofRows
private theorem box12112_30_gram798_left_eq : splitChild? row12112Orientation.signs box12112_30_gram790_right 0 0 2 8 (-130922616308686) false = box12112_30_gram798_left := by decide +kernel

private def box12112_30_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram790_right 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram798_right : Option (Grid 12) := box12112_30_gram798_rightRows.map Grid.ofRows
private theorem box12112_30_gram798_right_eq : splitChild? row12112Orientation.signs box12112_30_gram790_right 0 0 2 8 (-130922616308686) true = box12112_30_gram798_right := by decide +kernel

private def box12112_30_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram798_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37272859183b2639362713292717521728575217283718381528132))).map Grid.toRows)
private def box12112_30_gram799_run0 : Option (Grid 12) := box12112_30_gram799_run0Rows.map Grid.ofRows
private theorem box12112_30_gram799_run0_eq : (box12112_30_gram798_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37272859183b2639362713292717521728575217283718381528132)) = box12112_30_gram799_run0 := by decide +kernel

private theorem box12112_30_gram799_run : box12112_30_gram798_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37272859183b2639362713292717521728575217283718381528132) = box12112_30_gram799_run0 :=
  box12112_30_gram799_run0_eq

private def box12112_30_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram799_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram799_left : Option (Grid 12) := box12112_30_gram799_leftRows.map Grid.ofRows
private theorem box12112_30_gram799_left_eq : splitChild? row12112Orientation.signs box12112_30_gram799_run0 0 0 2 3 (59764143696730) false = box12112_30_gram799_left := by decide +kernel

private def box12112_30_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram799_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram799_right : Option (Grid 12) := box12112_30_gram799_rightRows.map Grid.ofRows
private theorem box12112_30_gram799_right_eq : splitChild? row12112Orientation.signs box12112_30_gram799_run0 0 0 2 3 (59764143696730) true = box12112_30_gram799_right := by decide +kernel

private def box12112_30_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram799_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563a982b372a2b19271a251b321b1a5a19472839183b563b26393626532b1328132713251322130))).map Grid.toRows)
private def box12112_30_gram800_run0 : Option (Grid 12) := box12112_30_gram800_run0Rows.map Grid.ofRows
private theorem box12112_30_gram800_run0_eq : (box12112_30_gram799_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563a982b372a2b19271a251b321b1a5a19472839183b563b26393626532b1328132713251322130)) = box12112_30_gram800_run0 := by decide +kernel

private theorem box12112_30_gram800_run : box12112_30_gram799_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563a982b372a2b19271a251b321b1a5a19472839183b563b26393626532b1328132713251322130) = box12112_30_gram800_run0 :=
  box12112_30_gram800_run0_eq

def box12112_30_gram800 : Tree 12 := .close 23 0x51bab1a5a194b563a982b372a2b19271a251b321b1a5a19472839183b563b26393626532b1328132713251322130
private theorem box12112_30_gram800_checked : box12112_30_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram799_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram800_run (by decide +kernel)

private def box12112_30_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram799_right.bind (run row12112Orientation.signs 31 0x326464b342b3b4634263b372b432436164514351425154bab563b263b372b43243915461421072839183b2634253b3729362653281326132513292712130))).map Grid.toRows)
private def box12112_30_gram801_run0 : Option (Grid 12) := box12112_30_gram801_run0Rows.map Grid.ofRows
private theorem box12112_30_gram801_run0_eq : (box12112_30_gram799_right.bind (run row12112Orientation.signs 31 0x326464b342b3b4634263b372b432436164514351425154bab563b263b372b43243915461421072839183b2634253b3729362653281326132513292712130)) = box12112_30_gram801_run0 := by decide +kernel

private theorem box12112_30_gram801_run : box12112_30_gram799_right.bind (run row12112Orientation.signs 31 0x326464b342b3b4634263b372b432436164514351425154bab563b263b372b43243915461421072839183b2634253b3729362653281326132513292712130) = box12112_30_gram801_run0 :=
  box12112_30_gram801_run0_eq

def box12112_30_gram801 : Tree 12 := .close 31 0x326464b342b3b4634263b372b432436164514351425154bab563b263b372b43243915461421072839183b2634253b3729362653281326132513292712130
private theorem box12112_30_gram801_checked : box12112_30_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram799_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram801_run (by decide +kernel)

def box12112_30_gram799 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b37272859183b2639362713292717521728575217283718381528132 2 3 (59764143696730) box12112_30_gram800 box12112_30_gram801
private theorem box12112_30_gram799_checked : box12112_30_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram798_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram799_run box12112_30_gram799_left_eq box12112_30_gram799_right_eq box12112_30_gram800_checked box12112_30_gram801_checked

private def box12112_30_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram798_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729183b263b3729362927172857563b263653276835382))).map Grid.toRows)
private def box12112_30_gram802_run0 : Option (Grid 12) := box12112_30_gram802_run0Rows.map Grid.ofRows
private theorem box12112_30_gram802_run0_eq : (box12112_30_gram798_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729183b263b3729362927172857563b263653276835382)) = box12112_30_gram802_run0 := by decide +kernel

private theorem box12112_30_gram802_run : box12112_30_gram798_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729183b263b3729362927172857563b263653276835382) = box12112_30_gram802_run0 :=
  box12112_30_gram802_run0_eq

private def box12112_30_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram802_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram802_left : Option (Grid 12) := box12112_30_gram802_leftRows.map Grid.ofRows
private theorem box12112_30_gram802_left_eq : splitChild? row12112Orientation.signs box12112_30_gram802_run0 0 0 2 3 (59764143696730) false = box12112_30_gram802_left := by decide +kernel

private def box12112_30_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram802_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram802_right : Option (Grid 12) := box12112_30_gram802_rightRows.map Grid.ofRows
private theorem box12112_30_gram802_right_eq : splitChild? row12112Orientation.signs box12112_30_gram802_run0 0 0 2 3 (59764143696730) true = box12112_30_gram802_right := by decide +kernel

private def box12112_30_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram802_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172653271325132a1947283b26353829162613292712130))).map Grid.toRows)
private def box12112_30_gram803_run0 : Option (Grid 12) := box12112_30_gram803_run0Rows.map Grid.ofRows
private theorem box12112_30_gram803_run0_eq : (box12112_30_gram802_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172653271325132a1947283b26353829162613292712130)) = box12112_30_gram803_run0 := by decide +kernel

private theorem box12112_30_gram803_run : box12112_30_gram802_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172653271325132a1947283b26353829162613292712130) = box12112_30_gram803_run0 :=
  box12112_30_gram803_run0_eq

def box12112_30_gram803 : Tree 12 := .close 15 0xb1a5b563b372b172653271325132a1947283b26353829162613292712130
private theorem box12112_30_gram803_checked : box12112_30_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram802_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram803_run (by decide +kernel)

private def box12112_30_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram802_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b372b172936265327132513292717283b2635382b37281322130))).map Grid.toRows)
private def box12112_30_gram804_run0 : Option (Grid 12) := box12112_30_gram804_run0Rows.map Grid.ofRows
private theorem box12112_30_gram804_run0_eq : (box12112_30_gram802_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b372b172936265327132513292717283b2635382b37281322130)) = box12112_30_gram804_run0 := by decide +kernel

private theorem box12112_30_gram804_run : box12112_30_gram802_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b372b172936265327132513292717283b2635382b37281322130) = box12112_30_gram804_run0 :=
  box12112_30_gram804_run0_eq

def box12112_30_gram804 : Tree 12 := .close 18 0x51bab1a5a1949183b563b372b172936265327132513292717283b2635382b37281322130
private theorem box12112_30_gram804_checked : box12112_30_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram802_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram804_run (by decide +kernel)

def box12112_30_gram802 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729183b263b3729362927172857563b263653276835382 2 3 (59764143696730) box12112_30_gram803 box12112_30_gram804
private theorem box12112_30_gram802_checked : box12112_30_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram798_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram802_run box12112_30_gram802_left_eq box12112_30_gram802_right_eq box12112_30_gram803_checked box12112_30_gram804_checked

def box12112_30_gram798 : Tree 12 := .split 0 0x0 2 8 (-130922616308686) box12112_30_gram799 box12112_30_gram802
private theorem box12112_30_gram798_checked : box12112_30_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram790_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram798_run box12112_30_gram798_left_eq box12112_30_gram798_right_eq box12112_30_gram799_checked box12112_30_gram802_checked

def box12112_30_gram790 : Tree 12 := .split 9 0x72857521728575217283b162813251322130 3 6 (33540154705774) box12112_30_gram791 box12112_30_gram798
private theorem box12112_30_gram790_checked : box12112_30_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram789_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram790_run box12112_30_gram790_left_eq box12112_30_gram790_right_eq box12112_30_gram791_checked box12112_30_gram798_checked

private def box12112_30_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram789_right.bind (run row12112Orientation.signs 9 0x752172859271752172834253b16251322130))).map Grid.toRows)
private def box12112_30_gram805_run0 : Option (Grid 12) := box12112_30_gram805_run0Rows.map Grid.ofRows
private theorem box12112_30_gram805_run0_eq : (box12112_30_gram789_right.bind (run row12112Orientation.signs 9 0x752172859271752172834253b16251322130)) = box12112_30_gram805_run0 := by decide +kernel

private theorem box12112_30_gram805_run : box12112_30_gram789_right.bind (run row12112Orientation.signs 9 0x752172859271752172834253b16251322130) = box12112_30_gram805_run0 :=
  box12112_30_gram805_run0_eq

private def box12112_30_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram805_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram805_left : Option (Grid 12) := box12112_30_gram805_leftRows.map Grid.ofRows
private theorem box12112_30_gram805_left_eq : splitChild? row12112Orientation.signs box12112_30_gram805_run0 0 0 3 6 (33540154705774) false = box12112_30_gram805_left := by decide +kernel

private def box12112_30_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram805_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram805_right : Option (Grid 12) := box12112_30_gram805_rightRows.map Grid.ofRows
private theorem box12112_30_gram805_right_eq : splitChild? row12112Orientation.signs box12112_30_gram805_run0 0 0 3 6 (33540154705774) true = box12112_30_gram805_right := by decide +kernel

private def box12112_30_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram805_left.bind (run row12112Orientation.signs 10 0xb387b860b0637063936290628632763261326032))).map Grid.toRows)
private def box12112_30_gram806_run0 : Option (Grid 12) := box12112_30_gram806_run0Rows.map Grid.ofRows
private theorem box12112_30_gram806_run0_eq : (box12112_30_gram805_left.bind (run row12112Orientation.signs 10 0xb387b860b0637063936290628632763261326032)) = box12112_30_gram806_run0 := by decide +kernel

private theorem box12112_30_gram806_run : box12112_30_gram805_left.bind (run row12112Orientation.signs 10 0xb387b860b0637063936290628632763261326032) = box12112_30_gram806_run0 :=
  box12112_30_gram806_run0_eq

private def box12112_30_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram806_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram806_left : Option (Grid 12) := box12112_30_gram806_leftRows.map Grid.ofRows
private theorem box12112_30_gram806_left_eq : splitChild? row12112Orientation.signs box12112_30_gram806_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram806_left := by decide +kernel

private def box12112_30_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram806_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram806_right : Option (Grid 12) := box12112_30_gram806_rightRows.map Grid.ofRows
private theorem box12112_30_gram806_right_eq : splitChild? row12112Orientation.signs box12112_30_gram806_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram806_right := by decide +kernel

private def box12112_30_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram806_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672839183718386328132))).map Grid.toRows)
private def box12112_30_gram807_run0 : Option (Grid 12) := box12112_30_gram807_run0Rows.map Grid.ofRows
private theorem box12112_30_gram807_run0_eq : (box12112_30_gram806_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672839183718386328132)) = box12112_30_gram807_run0 := by decide +kernel

private theorem box12112_30_gram807_run : box12112_30_gram806_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672839183718386328132) = box12112_30_gram807_run0 :=
  box12112_30_gram807_run0_eq

def box12112_30_gram807 : Tree 12 := .close 12 0x819681939183869293629271928672839183718386328132
private theorem box12112_30_gram807_checked : box12112_30_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram806_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram807_run (by decide +kernel)

private def box12112_30_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram806_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639071728591838152))).map Grid.toRows)
private def box12112_30_gram808_run0 : Option (Grid 12) := box12112_30_gram808_run0Rows.map Grid.ofRows
private theorem box12112_30_gram808_run0_eq : (box12112_30_gram806_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639071728591838152)) = box12112_30_gram808_run0 := by decide +kernel

private theorem box12112_30_gram808_run : box12112_30_gram806_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639071728591838152) = box12112_30_gram808_run0 :=
  box12112_30_gram808_run0_eq

private def box12112_30_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram808_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram808_left : Option (Grid 12) := box12112_30_gram808_leftRows.map Grid.ofRows
private theorem box12112_30_gram808_left_eq : splitChild? row12112Orientation.signs box12112_30_gram808_run0 0 0 2 3 (71719252393982) false = box12112_30_gram808_left := by decide +kernel

private def box12112_30_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram808_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram808_right : Option (Grid 12) := box12112_30_gram808_rightRows.map Grid.ofRows
private theorem box12112_30_gram808_right_eq : splitChild? row12112Orientation.signs box12112_30_gram808_run0 0 0 2 3 (71719252393982) true = box12112_30_gram808_right := by decide +kernel

private def box12112_30_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram808_left.bind (run row12112Orientation.signs 32 0x42b3b463b26342636453b34243616451425154ba42966194b563b463b372b432436164304210b2634063b37240314321b263b37243919271421072839183b263b3729362653281326132513260322130))).map Grid.toRows)
private def box12112_30_gram809_run0 : Option (Grid 12) := box12112_30_gram809_run0Rows.map Grid.ofRows
private theorem box12112_30_gram809_run0_eq : (box12112_30_gram808_left.bind (run row12112Orientation.signs 32 0x42b3b463b26342636453b34243616451425154ba42966194b563b463b372b432436164304210b2634063b37240314321b263b37243919271421072839183b263b3729362653281326132513260322130)) = box12112_30_gram809_run0 := by decide +kernel

private def box12112_30_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram809_run0.bind (run row12112Orientation.signs 8 0x42b3b463b26342636453b34243616451))).map Grid.toRows)
private def box12112_30_gram809_run32 : Option (Grid 12) := box12112_30_gram809_run32Rows.map Grid.ofRows
private theorem box12112_30_gram809_run32_eq : (box12112_30_gram809_run0.bind (run row12112Orientation.signs 8 0x42b3b463b26342636453b34243616451)) = box12112_30_gram809_run32 := by decide +kernel

private theorem box12112_30_gram809_run : box12112_30_gram808_left.bind (run row12112Orientation.signs 40 0x42b3b463b26342636453b34243616451425154ba42966194b563b463b372b432436164304210b2634063b37240314321b263b37243919271421072839183b263b3729362653281326132513260322130) = box12112_30_gram809_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x42b3b463b26342636453b34243616451425154ba42966194b563b463b372b432436164304210b2634063b37240314321b263b37243919271421072839183b263b3729362653281326132513260322130 box12112_30_gram809_run0_eq (box12112_30_gram809_run32_eq)

def box12112_30_gram809 : Tree 12 := .close 40 0x42b3b463b26342636453b34243616451425154ba42966194b563b463b372b432436164304210b2634063b37240314321b263b37243919271421072839183b263b3729362653281326132513260322130
private theorem box12112_30_gram809_checked : box12112_30_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram808_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram809_run (by decide +kernel)

private def box12112_30_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram808_right.bind (run row12112Orientation.signs 32 0x864186906198819690869183816393628491869092869183936290629071869092869183718386737063936290628152805286327632813261326032503292712130))).map Grid.toRows)
private def box12112_30_gram810_run0 : Option (Grid 12) := box12112_30_gram810_run0Rows.map Grid.ofRows
private theorem box12112_30_gram810_run0_eq : (box12112_30_gram808_right.bind (run row12112Orientation.signs 32 0x864186906198819690869183816393628491869092869183936290629071869092869183718386737063936290628152805286327632813261326032503292712130)) = box12112_30_gram810_run0 := by decide +kernel

private def box12112_30_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram810_run0.bind (run row12112Orientation.signs 1 0x8641))).map Grid.toRows)
private def box12112_30_gram810_run32 : Option (Grid 12) := box12112_30_gram810_run32Rows.map Grid.ofRows
private theorem box12112_30_gram810_run32_eq : (box12112_30_gram810_run0.bind (run row12112Orientation.signs 1 0x8641)) = box12112_30_gram810_run32 := by decide +kernel

private theorem box12112_30_gram810_run : box12112_30_gram808_right.bind (run row12112Orientation.signs 33 0x864186906198819690869183816393628491869092869183936290629071869092869183718386737063936290628152805286327632813261326032503292712130) = box12112_30_gram810_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x864186906198819690869183816393628491869092869183936290629071869092869183718386737063936290628152805286327632813261326032503292712130 box12112_30_gram810_run0_eq (box12112_30_gram810_run32_eq)

def box12112_30_gram810 : Tree 12 := .close 33 0x864186906198819690869183816393628491869092869183936290629071869092869183718386737063936290628152805286327632813261326032503292712130
private theorem box12112_30_gram810_checked : box12112_30_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram808_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram810_run (by decide +kernel)

def box12112_30_gram808 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639071728591838152 2 3 (71719252393982) box12112_30_gram809 box12112_30_gram810
private theorem box12112_30_gram808_checked : box12112_30_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram806_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram808_run box12112_30_gram808_left_eq box12112_30_gram808_right_eq box12112_30_gram809_checked box12112_30_gram810_checked

def box12112_30_gram806 : Tree 12 := .split 10 0xb387b860b0637063936290628632763261326032 2 8 (-130922616308686) box12112_30_gram807 box12112_30_gram808
private theorem box12112_30_gram806_checked : box12112_30_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram805_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram806_run box12112_30_gram806_left_eq box12112_30_gram806_right_eq box12112_30_gram807_checked box12112_30_gram808_checked

private def box12112_30_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram805_right.bind (run row12112Orientation.signs 4 0x8673936276326132))).map Grid.toRows)
private def box12112_30_gram811_run0 : Option (Grid 12) := box12112_30_gram811_run0Rows.map Grid.ofRows
private theorem box12112_30_gram811_run0_eq : (box12112_30_gram805_right.bind (run row12112Orientation.signs 4 0x8673936276326132)) = box12112_30_gram811_run0 := by decide +kernel

private theorem box12112_30_gram811_run : box12112_30_gram805_right.bind (run row12112Orientation.signs 4 0x8673936276326132) = box12112_30_gram811_run0 :=
  box12112_30_gram811_run0_eq

private def box12112_30_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram811_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram811_left : Option (Grid 12) := box12112_30_gram811_leftRows.map Grid.ofRows
private theorem box12112_30_gram811_left_eq : splitChild? row12112Orientation.signs box12112_30_gram811_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram811_left := by decide +kernel

private def box12112_30_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram811_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram811_right : Option (Grid 12) := box12112_30_gram811_rightRows.map Grid.ofRows
private theorem box12112_30_gram811_right_eq : splitChild? row12112Orientation.signs box12112_30_gram811_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram811_right := by decide +kernel

private def box12112_30_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram811_left.bind (run row12112Orientation.signs 19 0x6194649164818196849381939183869293624391927192867285728391837183815286328132))).map Grid.toRows)
private def box12112_30_gram812_run0 : Option (Grid 12) := box12112_30_gram812_run0Rows.map Grid.ofRows
private theorem box12112_30_gram812_run0_eq : (box12112_30_gram811_left.bind (run row12112Orientation.signs 19 0x6194649164818196849381939183869293624391927192867285728391837183815286328132)) = box12112_30_gram812_run0 := by decide +kernel

private theorem box12112_30_gram812_run : box12112_30_gram811_left.bind (run row12112Orientation.signs 19 0x6194649164818196849381939183869293624391927192867285728391837183815286328132) = box12112_30_gram812_run0 :=
  box12112_30_gram812_run0_eq

def box12112_30_gram812 : Tree 12 := .close 19 0x6194649164818196849381939183869293624391927192867285728391837183815286328132
private theorem box12112_30_gram812_checked : box12112_30_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram811_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram812_run (by decide +kernel)

private def box12112_30_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram811_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263936292717285918381528132))).map Grid.toRows)
private def box12112_30_gram813_run0 : Option (Grid 12) := box12112_30_gram813_run0Rows.map Grid.ofRows
private theorem box12112_30_gram813_run0_eq : (box12112_30_gram811_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263936292717285918381528132)) = box12112_30_gram813_run0 := by decide +kernel

private theorem box12112_30_gram813_run : box12112_30_gram811_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263936292717285918381528132) = box12112_30_gram813_run0 :=
  box12112_30_gram813_run0_eq

private def box12112_30_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram813_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram813_left : Option (Grid 12) := box12112_30_gram813_leftRows.map Grid.ofRows
private theorem box12112_30_gram813_left_eq : splitChild? row12112Orientation.signs box12112_30_gram813_run0 0 0 2 3 (71719252393982) false = box12112_30_gram813_left := by decide +kernel

private def box12112_30_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram813_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram813_right : Option (Grid 12) := box12112_30_gram813_rightRows.map Grid.ofRows
private theorem box12112_30_gram813_right_eq : splitChild? row12112Orientation.signs box12112_30_gram813_run0 0 0 2 3 (71719252393982) true = box12112_30_gram813_right := by decide +kernel

private def box12112_30_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram813_left.bind (run row12112Orientation.signs 25 0xb241b4214263436164514351425154bab563b372b4324321b263b372b1724391421072839183936265327132613251322130))).map Grid.toRows)
private def box12112_30_gram814_run0 : Option (Grid 12) := box12112_30_gram814_run0Rows.map Grid.ofRows
private theorem box12112_30_gram814_run0_eq : (box12112_30_gram813_left.bind (run row12112Orientation.signs 25 0xb241b4214263436164514351425154bab563b372b4324321b263b372b1724391421072839183936265327132613251322130)) = box12112_30_gram814_run0 := by decide +kernel

private theorem box12112_30_gram814_run : box12112_30_gram813_left.bind (run row12112Orientation.signs 25 0xb241b4214263436164514351425154bab563b372b4324321b263b372b1724391421072839183936265327132613251322130) = box12112_30_gram814_run0 :=
  box12112_30_gram814_run0_eq

def box12112_30_gram814 : Tree 12 := .close 25 0xb241b4214263436164514351425154bab563b372b4324321b263b372b1724391421072839183936265327132613251322130
private theorem box12112_30_gram814_checked : box12112_30_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram813_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram814_run (by decide +kernel)

private def box12112_30_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram813_right.bind (run row12112Orientation.signs 31 0xb241b4214263b17243614251643054bab563b263b372b43240314321b263b37243914210728391837183b2634253b3728152653281326132513260322130))).map Grid.toRows)
private def box12112_30_gram815_run0 : Option (Grid 12) := box12112_30_gram815_run0Rows.map Grid.ofRows
private theorem box12112_30_gram815_run0_eq : (box12112_30_gram813_right.bind (run row12112Orientation.signs 31 0xb241b4214263b17243614251643054bab563b263b372b43240314321b263b37243914210728391837183b2634253b3728152653281326132513260322130)) = box12112_30_gram815_run0 := by decide +kernel

private theorem box12112_30_gram815_run : box12112_30_gram813_right.bind (run row12112Orientation.signs 31 0xb241b4214263b17243614251643054bab563b263b372b43240314321b263b37243914210728391837183b2634253b3728152653281326132513260322130) = box12112_30_gram815_run0 :=
  box12112_30_gram815_run0_eq

def box12112_30_gram815 : Tree 12 := .close 31 0xb241b4214263b17243614251643054bab563b263b372b43240314321b263b37243914210728391837183b2634253b3728152653281326132513260322130
private theorem box12112_30_gram815_checked : box12112_30_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram813_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram815_run (by decide +kernel)

def box12112_30_gram813 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263936292717285918381528132 2 3 (71719252393982) box12112_30_gram814 box12112_30_gram815
private theorem box12112_30_gram813_checked : box12112_30_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram811_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram813_run box12112_30_gram813_left_eq box12112_30_gram813_right_eq box12112_30_gram814_checked box12112_30_gram815_checked

def box12112_30_gram811 : Tree 12 := .split 4 0x8673936276326132 2 8 (-130922616308686) box12112_30_gram812 box12112_30_gram813
private theorem box12112_30_gram811_checked : box12112_30_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram805_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram811_run box12112_30_gram811_left_eq box12112_30_gram811_right_eq box12112_30_gram812_checked box12112_30_gram813_checked

def box12112_30_gram805 : Tree 12 := .split 9 0x752172859271752172834253b16251322130 3 6 (33540154705774) box12112_30_gram806 box12112_30_gram811
private theorem box12112_30_gram805_checked : box12112_30_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram789_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram805_run box12112_30_gram805_left_eq box12112_30_gram805_right_eq box12112_30_gram806_checked box12112_30_gram811_checked

def box12112_30_gram789 : Tree 12 := .split 0 0x0 2 3 (65741698045356) box12112_30_gram790 box12112_30_gram805
private theorem box12112_30_gram789_checked : box12112_30_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram785_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram789_run box12112_30_gram789_left_eq box12112_30_gram789_right_eq box12112_30_gram790_checked box12112_30_gram805_checked

def box12112_30_gram785 : Tree 12 := .split 6 0x513250635162653261326032 2 8 (-142149976792584) box12112_30_gram786 box12112_30_gram789
theorem box12112_30_gram785_checked : box12112_30_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram784_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram785_run box12112_30_gram785_left_eq box12112_30_gram785_right_eq box12112_30_gram786_checked box12112_30_gram789_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
