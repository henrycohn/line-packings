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
private def box12112_30_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram741_right.bind (run row12112Orientation.signs 2 0xb1737285))).map Grid.toRows)
private def box12112_30_gram771_run0 : Option (Grid 12) := box12112_30_gram771_run0Rows.map Grid.ofRows
private theorem box12112_30_gram771_run0_eq : (box12112_30_gram741_right.bind (run row12112Orientation.signs 2 0xb1737285)) = box12112_30_gram771_run0 := by decide +kernel

private theorem box12112_30_gram771_run : box12112_30_gram741_right.bind (run row12112Orientation.signs 2 0xb1737285) = box12112_30_gram771_run0 :=
  box12112_30_gram771_run0_eq

private def box12112_30_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram771_run0 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram771_left : Option (Grid 12) := box12112_30_gram771_leftRows.map Grid.ofRows
private theorem box12112_30_gram771_left_eq : splitChild? row12112Orientation.signs box12112_30_gram771_run0 0 0 2 3 (41831480650853) false = box12112_30_gram771_left := by decide +kernel

private def box12112_30_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram771_run0 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram771_right : Option (Grid 12) := box12112_30_gram771_rightRows.map Grid.ofRows
private theorem box12112_30_gram771_right_eq : splitChild? row12112Orientation.signs box12112_30_gram771_run0 0 0 2 3 (41831480650853) true = box12112_30_gram771_right := by decide +kernel

private def box12112_30_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram771_left.bind (run row12112Orientation.signs 32 0x51baa1865186a6b8a8b5b863b372b832a632b5326532b1328132a2b8a3b65386a8b5b863b563b2638163b372b83286328673b263b372763265327283b263726361322130))).map Grid.toRows)
private def box12112_30_gram772_run0 : Option (Grid 12) := box12112_30_gram772_run0Rows.map Grid.ofRows
private theorem box12112_30_gram772_run0_eq : (box12112_30_gram771_left.bind (run row12112Orientation.signs 32 0x51baa1865186a6b8a8b5b863b372b832a632b5326532b1328132a2b8a3b65386a8b5b863b563b2638163b372b83286328673b263b372763265327283b263726361322130)) = box12112_30_gram772_run0 := by decide +kernel

private def box12112_30_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram772_run0.bind (run row12112Orientation.signs 2 0x51baa186))).map Grid.toRows)
private def box12112_30_gram772_run32 : Option (Grid 12) := box12112_30_gram772_run32Rows.map Grid.ofRows
private theorem box12112_30_gram772_run32_eq : (box12112_30_gram772_run0.bind (run row12112Orientation.signs 2 0x51baa186)) = box12112_30_gram772_run32 := by decide +kernel

private theorem box12112_30_gram772_run : box12112_30_gram771_left.bind (run row12112Orientation.signs 34 0x51baa1865186a6b8a8b5b863b372b832a632b5326532b1328132a2b8a3b65386a8b5b863b563b2638163b372b83286328673b263b372763265327283b263726361322130) = box12112_30_gram772_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51baa1865186a6b8a8b5b863b372b832a632b5326532b1328132a2b8a3b65386a8b5b863b563b2638163b372b83286328673b263b372763265327283b263726361322130 box12112_30_gram772_run0_eq (box12112_30_gram772_run32_eq)

def box12112_30_gram772 : Tree 12 := .close 34 0x51baa1865186a6b8a8b5b863b372b832a632b5326532b1328132a2b8a3b65386a8b5b863b563b2638163b372b83286328673b263b372763265327283b263726361322130
private theorem box12112_30_gram772_checked : box12112_30_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram771_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram772_run (by decide +kernel)

private def box12112_30_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram771_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_30_gram773_run0 : Option (Grid 12) := box12112_30_gram773_run0Rows.map Grid.ofRows
private theorem box12112_30_gram773_run0_eq : (box12112_30_gram771_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram773_run0 := by decide +kernel

private theorem box12112_30_gram773_run : box12112_30_gram771_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram773_run0 :=
  box12112_30_gram773_run0_eq

private def box12112_30_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram773_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram773_left : Option (Grid 12) := box12112_30_gram773_leftRows.map Grid.ofRows
private theorem box12112_30_gram773_left_eq : splitChild? row12112Orientation.signs box12112_30_gram773_run0 0 0 3 6 (57003352704467) false = box12112_30_gram773_left := by decide +kernel

private def box12112_30_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram773_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram773_right : Option (Grid 12) := box12112_30_gram773_rightRows.map Grid.ofRows
private theorem box12112_30_gram773_right_eq : splitChild? row12112Orientation.signs box12112_30_gram773_run0 0 0 3 6 (57003352704467) true = box12112_30_gram773_right := by decide +kernel

private def box12112_30_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram773_left.bind (run row12112Orientation.signs 14 0xb863b263b3728673b263b37276327283b263b3727285756372637683))).map Grid.toRows)
private def box12112_30_gram774_run0 : Option (Grid 12) := box12112_30_gram774_run0Rows.map Grid.ofRows
private theorem box12112_30_gram774_run0_eq : (box12112_30_gram773_left.bind (run row12112Orientation.signs 14 0xb863b263b3728673b263b37276327283b263b3727285756372637683)) = box12112_30_gram774_run0 := by decide +kernel

private theorem box12112_30_gram774_run : box12112_30_gram773_left.bind (run row12112Orientation.signs 14 0xb863b263b3728673b263b37276327283b263b3727285756372637683) = box12112_30_gram774_run0 :=
  box12112_30_gram774_run0_eq

private def box12112_30_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram774_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram774_left : Option (Grid 12) := box12112_30_gram774_leftRows.map Grid.ofRows
private theorem box12112_30_gram774_left_eq : splitChild? row12112Orientation.signs box12112_30_gram774_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram774_left := by decide +kernel

private def box12112_30_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram774_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram774_right : Option (Grid 12) := box12112_30_gram774_rightRows.map Grid.ofRows
private theorem box12112_30_gram774_right_eq : splitChild? row12112Orientation.signs box12112_30_gram774_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram774_right := by decide +kernel

private def box12112_30_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram774_left.bind (run row12112Orientation.signs 3 0xb37271327283))).map Grid.toRows)
private def box12112_30_gram775_run0 : Option (Grid 12) := box12112_30_gram775_run0Rows.map Grid.ofRows
private theorem box12112_30_gram775_run0_eq : (box12112_30_gram774_left.bind (run row12112Orientation.signs 3 0xb37271327283)) = box12112_30_gram775_run0 := by decide +kernel

private theorem box12112_30_gram775_run : box12112_30_gram774_left.bind (run row12112Orientation.signs 3 0xb37271327283) = box12112_30_gram775_run0 :=
  box12112_30_gram775_run0_eq

private def box12112_30_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram775_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram775_left : Option (Grid 12) := box12112_30_gram775_leftRows.map Grid.ofRows
private theorem box12112_30_gram775_left_eq : splitChild? row12112Orientation.signs box12112_30_gram775_run0 0 0 2 3 (47809034999479) false = box12112_30_gram775_left := by decide +kernel

private def box12112_30_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram775_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram775_right : Option (Grid 12) := box12112_30_gram775_rightRows.map Grid.ofRows
private theorem box12112_30_gram775_right_eq : splitChild? row12112Orientation.signs box12112_30_gram775_run0 0 0 2 3 (47809034999479) true = box12112_30_gram775_right := by decide +kernel

private def box12112_30_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram775_left.bind (run row12112Orientation.signs 21 0xb1a5b563b372b172a15271325132a2b1b1a5a1947283b563b263538291626532b1326132513292712130))).map Grid.toRows)
private def box12112_30_gram776_run0 : Option (Grid 12) := box12112_30_gram776_run0Rows.map Grid.ofRows
private theorem box12112_30_gram776_run0_eq : (box12112_30_gram775_left.bind (run row12112Orientation.signs 21 0xb1a5b563b372b172a15271325132a2b1b1a5a1947283b563b263538291626532b1326132513292712130)) = box12112_30_gram776_run0 := by decide +kernel

private theorem box12112_30_gram776_run : box12112_30_gram775_left.bind (run row12112Orientation.signs 21 0xb1a5b563b372b172a15271325132a2b1b1a5a1947283b563b263538291626532b1326132513292712130) = box12112_30_gram776_run0 :=
  box12112_30_gram776_run0_eq

def box12112_30_gram776 : Tree 12 := .close 21 0xb1a5b563b372b172a15271325132a2b1b1a5a1947283b563b263538291626532b1326132513292712130
private theorem box12112_30_gram776_checked : box12112_30_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram775_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram776_run (by decide +kernel)

private def box12112_30_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram775_right.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1525132a2b1b1a5a1947283b563b263538291626532b1326132513292712130))).map Grid.toRows)
private def box12112_30_gram777_run0 : Option (Grid 12) := box12112_30_gram777_run0Rows.map Grid.ofRows
private theorem box12112_30_gram777_run0_eq : (box12112_30_gram775_right.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1525132a2b1b1a5a1947283b563b263538291626532b1326132513292712130)) = box12112_30_gram777_run0 := by decide +kernel

private theorem box12112_30_gram777_run : box12112_30_gram775_right.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1525132a2b1b1a5a1947283b563b263538291626532b1326132513292712130) = box12112_30_gram777_run0 :=
  box12112_30_gram777_run0_eq

def box12112_30_gram777 : Tree 12 := .close 20 0x51bab1a5b563b372a1525132a2b1b1a5a1947283b563b263538291626532b1326132513292712130
private theorem box12112_30_gram777_checked : box12112_30_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram775_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram777_run (by decide +kernel)

def box12112_30_gram775 : Tree 12 := .split 3 0xb37271327283 2 3 (47809034999479) box12112_30_gram776 box12112_30_gram777
private theorem box12112_30_gram775_checked : box12112_30_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram774_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram775_run box12112_30_gram775_left_eq box12112_30_gram775_right_eq box12112_30_gram776_checked box12112_30_gram777_checked

private def box12112_30_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram774_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b372a152653271325132a2b85386a8b57283b5635382b8328632))).map Grid.toRows)
private def box12112_30_gram778_run0 : Option (Grid 12) := box12112_30_gram778_run0Rows.map Grid.ofRows
private theorem box12112_30_gram778_run0_eq : (box12112_30_gram774_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b372a152653271325132a2b85386a8b57283b5635382b8328632)) = box12112_30_gram778_run0 := by decide +kernel

private theorem box12112_30_gram778_run : box12112_30_gram774_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b372a152653271325132a2b85386a8b57283b5635382b8328632) = box12112_30_gram778_run0 :=
  box12112_30_gram778_run0_eq

def box12112_30_gram778 : Tree 12 := .close 16 0x21b7b1a5b563b372a152653271325132a2b85386a8b57283b5635382b8328632
private theorem box12112_30_gram778_checked : box12112_30_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram774_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram778_run (by decide +kernel)

def box12112_30_gram774 : Tree 12 := .split 14 0xb863b263b3728673b263b37276327283b263b3727285756372637683 2 8 (-130922616308686) box12112_30_gram775 box12112_30_gram778
private theorem box12112_30_gram774_checked : box12112_30_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram774_run box12112_30_gram774_left_eq box12112_30_gram774_right_eq box12112_30_gram775_checked box12112_30_gram778_checked

private def box12112_30_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram773_right.bind (run row12112Orientation.signs 24 0xa6b2b132b263b372b2638163b372916292868673b263b37276327283b2637263b3727285a26576837563b26372636132))).map Grid.toRows)
private def box12112_30_gram779_run0 : Option (Grid 12) := box12112_30_gram779_run0Rows.map Grid.ofRows
private theorem box12112_30_gram779_run0_eq : (box12112_30_gram773_right.bind (run row12112Orientation.signs 24 0xa6b2b132b263b372b2638163b372916292868673b263b37276327283b2637263b3727285a26576837563b26372636132)) = box12112_30_gram779_run0 := by decide +kernel

private theorem box12112_30_gram779_run : box12112_30_gram773_right.bind (run row12112Orientation.signs 24 0xa6b2b132b263b372b2638163b372916292868673b263b37276327283b2637263b3727285a26576837563b26372636132) = box12112_30_gram779_run0 :=
  box12112_30_gram779_run0_eq

private def box12112_30_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram779_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram779_left : Option (Grid 12) := box12112_30_gram779_leftRows.map Grid.ofRows
private theorem box12112_30_gram779_left_eq : splitChild? row12112Orientation.signs box12112_30_gram779_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram779_left := by decide +kernel

private def box12112_30_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram779_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram779_right : Option (Grid 12) := box12112_30_gram779_rightRows.map Grid.ofRows
private theorem box12112_30_gram779_right_eq : splitChild? row12112Orientation.signs box12112_30_gram779_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram779_right := by decide +kernel

private theorem box12112_30_gram780_run : box12112_30_gram779_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram779_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram779_left

private def box12112_30_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram779_left 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram780_left : Option (Grid 12) := box12112_30_gram780_leftRows.map Grid.ofRows
private theorem box12112_30_gram780_left_eq : splitChild? row12112Orientation.signs box12112_30_gram779_left 0 0 2 3 (47809034999479) false = box12112_30_gram780_left := by decide +kernel

private def box12112_30_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram779_left 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram780_right : Option (Grid 12) := box12112_30_gram780_rightRows.map Grid.ofRows
private theorem box12112_30_gram780_right_eq : splitChild? row12112Orientation.signs box12112_30_gram779_left 0 0 2 3 (47809034999479) true = box12112_30_gram780_right := by decide +kernel

private def box12112_30_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram780_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5a194b873b863b56381635382b372b362916286326532613251322130))).map Grid.toRows)
private def box12112_30_gram781_run0 : Option (Grid 12) := box12112_30_gram781_run0Rows.map Grid.ofRows
private theorem box12112_30_gram781_run0_eq : (box12112_30_gram780_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5a194b873b863b56381635382b372b362916286326532613251322130)) = box12112_30_gram781_run0 := by decide +kernel

private theorem box12112_30_gram781_run : box12112_30_gram780_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5a194b873b863b56381635382b372b362916286326532613251322130) = box12112_30_gram781_run0 :=
  box12112_30_gram781_run0_eq

def box12112_30_gram781 : Tree 12 := .close 19 0x51baa1b8a186a8b5b1a5a194b873b863b56381635382b372b362916286326532613251322130
private theorem box12112_30_gram781_checked : box12112_30_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram780_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram781_run (by decide +kernel)

private def box12112_30_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram780_right.bind (run row12112Orientation.signs 12 0x51bab1a5a152b5325132a2b1a1949162b132613292712130))).map Grid.toRows)
private def box12112_30_gram782_run0 : Option (Grid 12) := box12112_30_gram782_run0Rows.map Grid.ofRows
private theorem box12112_30_gram782_run0_eq : (box12112_30_gram780_right.bind (run row12112Orientation.signs 12 0x51bab1a5a152b5325132a2b1a1949162b132613292712130)) = box12112_30_gram782_run0 := by decide +kernel

private theorem box12112_30_gram782_run : box12112_30_gram780_right.bind (run row12112Orientation.signs 12 0x51bab1a5a152b5325132a2b1a1949162b132613292712130) = box12112_30_gram782_run0 :=
  box12112_30_gram782_run0_eq

def box12112_30_gram782 : Tree 12 := .close 12 0x51bab1a5a152b5325132a2b1a1949162b132613292712130
private theorem box12112_30_gram782_checked : box12112_30_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram780_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram782_run (by decide +kernel)

def box12112_30_gram780 : Tree 12 := .split 0 0x0 2 3 (47809034999479) box12112_30_gram781 box12112_30_gram782
private theorem box12112_30_gram780_checked : box12112_30_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram779_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram780_run box12112_30_gram780_left_eq box12112_30_gram780_right_eq box12112_30_gram781_checked box12112_30_gram782_checked

private def box12112_30_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram779_right.bind (run row12112Orientation.signs 32 0x9174916474b3b493978391837183b963615374b243b2b372936281526532b4328132613243914281645142515321213051bab387849674965496b98695869386538692863286a18691865186a8b5846576837283b863b563b263826365826382538286328132))).map Grid.toRows)
private def box12112_30_gram783_run0 : Option (Grid 12) := box12112_30_gram783_run0Rows.map Grid.ofRows
private theorem box12112_30_gram783_run0_eq : (box12112_30_gram779_right.bind (run row12112Orientation.signs 32 0x9174916474b3b493978391837183b963615374b243b2b372936281526532b4328132613243914281645142515321213051bab387849674965496b98695869386538692863286a18691865186a8b5846576837283b863b563b263826365826382538286328132)) = box12112_30_gram783_run0 := by decide +kernel

private def box12112_30_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram783_run0.bind (run row12112Orientation.signs 19 0x9174916474b3b493978391837183b963615374b243b2b372936281526532b432813261324391))).map Grid.toRows)
private def box12112_30_gram783_run32 : Option (Grid 12) := box12112_30_gram783_run32Rows.map Grid.ofRows
private theorem box12112_30_gram783_run32_eq : (box12112_30_gram783_run0.bind (run row12112Orientation.signs 19 0x9174916474b3b493978391837183b963615374b243b2b372936281526532b432813261324391)) = box12112_30_gram783_run32 := by decide +kernel

private theorem box12112_30_gram783_run : box12112_30_gram779_right.bind (run row12112Orientation.signs 51 0x9174916474b3b493978391837183b963615374b243b2b372936281526532b4328132613243914281645142515321213051bab387849674965496b98695869386538692863286a18691865186a8b5846576837283b863b563b263826365826382538286328132) = box12112_30_gram783_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x9174916474b3b493978391837183b963615374b243b2b372936281526532b4328132613243914281645142515321213051bab387849674965496b98695869386538692863286a18691865186a8b5846576837283b863b563b263826365826382538286328132 box12112_30_gram783_run0_eq (box12112_30_gram783_run32_eq)

def box12112_30_gram783 : Tree 12 := .close 51 0x9174916474b3b493978391837183b963615374b243b2b372936281526532b4328132613243914281645142515321213051bab387849674965496b98695869386538692863286a18691865186a8b5846576837283b863b563b263826365826382538286328132
private theorem box12112_30_gram783_checked : box12112_30_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram779_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram783_run (by decide +kernel)

def box12112_30_gram779 : Tree 12 := .split 24 0xa6b2b132b263b372b2638163b372916292868673b263b37276327283b2637263b3727285a26576837563b26372636132 2 8 (-130922616308686) box12112_30_gram780 box12112_30_gram783
private theorem box12112_30_gram779_checked : box12112_30_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram773_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram779_run box12112_30_gram779_left_eq box12112_30_gram779_right_eq box12112_30_gram780_checked box12112_30_gram783_checked

def box12112_30_gram773 : Tree 12 := .split 1 0x2130 3 6 (57003352704467) box12112_30_gram774 box12112_30_gram779
private theorem box12112_30_gram773_checked : box12112_30_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram771_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram773_run box12112_30_gram773_left_eq box12112_30_gram773_right_eq box12112_30_gram774_checked box12112_30_gram779_checked

def box12112_30_gram771 : Tree 12 := .split 2 0xb1737285 2 3 (41831480650853) box12112_30_gram772 box12112_30_gram773
theorem box12112_30_gram771_checked : box12112_30_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram741_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram771_run box12112_30_gram771_left_eq box12112_30_gram771_right_eq box12112_30_gram772_checked box12112_30_gram773_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
