module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram803_right.bind (run row12112Orientation.signs 3 0xb173b2637285))).map Grid.toRows)
private def box12112_31_gram843_run0 : Option (Grid 12) := box12112_31_gram843_run0Rows.map Grid.ofRows
private theorem box12112_31_gram843_run0_eq : (box12112_31_gram803_right.bind (run row12112Orientation.signs 3 0xb173b2637285)) = box12112_31_gram843_run0 := by decide +kernel

private theorem box12112_31_gram843_run : box12112_31_gram803_right.bind (run row12112Orientation.signs 3 0xb173b2637285) = box12112_31_gram843_run0 :=
  box12112_31_gram843_run0_eq

private def box12112_31_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram843_run0 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram843_left : Option (Grid 12) := box12112_31_gram843_leftRows.map Grid.ofRows
private theorem box12112_31_gram843_left_eq : splitChild? row12112Orientation.signs box12112_31_gram843_run0 0 0 2 3 (42237112476109) false = box12112_31_gram843_left := by decide +kernel

private def box12112_31_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram843_run0 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram843_right : Option (Grid 12) := box12112_31_gram843_rightRows.map Grid.ofRows
private theorem box12112_31_gram843_right_eq : splitChild? row12112Orientation.signs box12112_31_gram843_run0 0 0 2 3 (42237112476109) true = box12112_31_gram843_right := by decide +kernel

private def box12112_31_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram843_left.bind (run row12112Orientation.signs 32 0x5431431054ba51baa18643b2b4a242314031a6b85186a8b5b863a6b243b2b372b832b532b1328132a2b8429653869286a8b5b863b563b2638163b372b83286328673b263b372763265324210a2657283b2637263b37261322130))).map Grid.toRows)
private def box12112_31_gram844_run0 : Option (Grid 12) := box12112_31_gram844_run0Rows.map Grid.ofRows
private theorem box12112_31_gram844_run0_eq : (box12112_31_gram843_left.bind (run row12112Orientation.signs 32 0x5431431054ba51baa18643b2b4a242314031a6b85186a8b5b863a6b243b2b372b832b532b1328132a2b8429653869286a8b5b863b563b2638163b372b83286328673b263b372763265324210a2657283b2637263b37261322130)) = box12112_31_gram844_run0 := by decide +kernel

private def box12112_31_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram844_run0.bind (run row12112Orientation.signs 13 0x5431431054ba51baa18643b2b4a242314031a6b85186a8b5b863))).map Grid.toRows)
private def box12112_31_gram844_run32 : Option (Grid 12) := box12112_31_gram844_run32Rows.map Grid.ofRows
private theorem box12112_31_gram844_run32_eq : (box12112_31_gram844_run0.bind (run row12112Orientation.signs 13 0x5431431054ba51baa18643b2b4a242314031a6b85186a8b5b863)) = box12112_31_gram844_run32 := by decide +kernel

private theorem box12112_31_gram844_run : box12112_31_gram843_left.bind (run row12112Orientation.signs 45 0x5431431054ba51baa18643b2b4a242314031a6b85186a8b5b863a6b243b2b372b832b532b1328132a2b8429653869286a8b5b863b563b2638163b372b83286328673b263b372763265324210a2657283b2637263b37261322130) = box12112_31_gram844_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x5431431054ba51baa18643b2b4a242314031a6b85186a8b5b863a6b243b2b372b832b532b1328132a2b8429653869286a8b5b863b563b2638163b372b83286328673b263b372763265324210a2657283b2637263b37261322130 box12112_31_gram844_run0_eq (box12112_31_gram844_run32_eq)

def box12112_31_gram844 : Tree 12 := .close 45 0x5431431054ba51baa18643b2b4a242314031a6b85186a8b5b863a6b243b2b372b832b532b1328132a2b8429653869286a8b5b863b563b2638163b372b83286328673b263b372763265324210a2657283b2637263b37261322130
private theorem box12112_31_gram844_checked : box12112_31_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram843_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram844_run (by decide +kernel)

private def box12112_31_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram843_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_31_gram845_run0 : Option (Grid 12) := box12112_31_gram845_run0Rows.map Grid.ofRows
private theorem box12112_31_gram845_run0_eq : (box12112_31_gram843_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_31_gram845_run0 := by decide +kernel

private theorem box12112_31_gram845_run : box12112_31_gram843_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_31_gram845_run0 :=
  box12112_31_gram845_run0_eq

private def box12112_31_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram845_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram845_left : Option (Grid 12) := box12112_31_gram845_leftRows.map Grid.ofRows
private theorem box12112_31_gram845_left_eq : splitChild? row12112Orientation.signs box12112_31_gram845_run0 0 0 3 6 (57385793225457) false = box12112_31_gram845_left := by decide +kernel

private def box12112_31_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram845_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram845_right : Option (Grid 12) := box12112_31_gram845_rightRows.map Grid.ofRows
private theorem box12112_31_gram845_right_eq : splitChild? row12112Orientation.signs box12112_31_gram845_run0 0 0 3 6 (57385793225457) true = box12112_31_gram845_right := by decide +kernel

private def box12112_31_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram845_left.bind (run row12112Orientation.signs 10 0xb263b37272857563726376838652653261326032))).map Grid.toRows)
private def box12112_31_gram846_run0 : Option (Grid 12) := box12112_31_gram846_run0Rows.map Grid.ofRows
private theorem box12112_31_gram846_run0_eq : (box12112_31_gram845_left.bind (run row12112Orientation.signs 10 0xb263b37272857563726376838652653261326032)) = box12112_31_gram846_run0 := by decide +kernel

private theorem box12112_31_gram846_run : box12112_31_gram845_left.bind (run row12112Orientation.signs 10 0xb263b37272857563726376838652653261326032) = box12112_31_gram846_run0 :=
  box12112_31_gram846_run0_eq

private def box12112_31_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram846_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram846_left : Option (Grid 12) := box12112_31_gram846_leftRows.map Grid.ofRows
private theorem box12112_31_gram846_left_eq : splitChild? row12112Orientation.signs box12112_31_gram846_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram846_left := by decide +kernel

private def box12112_31_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram846_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram846_right : Option (Grid 12) := box12112_31_gram846_rightRows.map Grid.ofRows
private theorem box12112_31_gram846_right_eq : splitChild? row12112Orientation.signs box12112_31_gram846_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram846_right := by decide +kernel

private def box12112_31_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram846_left.bind (run row12112Orientation.signs 14 0xb372b263b372a8b5b863b563b263b063b37271327283b2635082b372))).map Grid.toRows)
private def box12112_31_gram847_run0 : Option (Grid 12) := box12112_31_gram847_run0Rows.map Grid.ofRows
private theorem box12112_31_gram847_run0_eq : (box12112_31_gram846_left.bind (run row12112Orientation.signs 14 0xb372b263b372a8b5b863b563b263b063b37271327283b2635082b372)) = box12112_31_gram847_run0 := by decide +kernel

private theorem box12112_31_gram847_run : box12112_31_gram846_left.bind (run row12112Orientation.signs 14 0xb372b263b372a8b5b863b563b263b063b37271327283b2635082b372) = box12112_31_gram847_run0 :=
  box12112_31_gram847_run0_eq

private def box12112_31_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram847_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram847_left : Option (Grid 12) := box12112_31_gram847_leftRows.map Grid.ofRows
private theorem box12112_31_gram847_left_eq : splitChild? row12112Orientation.signs box12112_31_gram847_run0 0 0 2 3 (48142616650169) false = box12112_31_gram847_left := by decide +kernel

private def box12112_31_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram847_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram847_right : Option (Grid 12) := box12112_31_gram847_rightRows.map Grid.ofRows
private theorem box12112_31_gram847_right_eq : splitChild? row12112Orientation.signs box12112_31_gram847_run0 0 0 2 3 (48142616650169) true = box12112_31_gram847_right := by decide +kernel

private def box12112_31_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram847_left.bind (run row12112Orientation.signs 30 0x21b7b1a5b563b263b372653271325132a150a0b8a8b5a085a1947283b863b563b26350635382b37291628062b832653261325132b032603292712130))).map Grid.toRows)
private def box12112_31_gram848_run0 : Option (Grid 12) := box12112_31_gram848_run0Rows.map Grid.ofRows
private theorem box12112_31_gram848_run0_eq : (box12112_31_gram847_left.bind (run row12112Orientation.signs 30 0x21b7b1a5b563b263b372653271325132a150a0b8a8b5a085a1947283b863b563b26350635382b37291628062b832653261325132b032603292712130)) = box12112_31_gram848_run0 := by decide +kernel

private theorem box12112_31_gram848_run : box12112_31_gram847_left.bind (run row12112Orientation.signs 30 0x21b7b1a5b563b263b372653271325132a150a0b8a8b5a085a1947283b863b563b26350635382b37291628062b832653261325132b032603292712130) = box12112_31_gram848_run0 :=
  box12112_31_gram848_run0_eq

def box12112_31_gram848 : Tree 12 := .close 30 0x21b7b1a5b563b263b372653271325132a150a0b8a8b5a085a1947283b863b563b26350635382b37291628062b832653261325132b032603292712130
private theorem box12112_31_gram848_checked : box12112_31_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram847_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram848_run (by decide +kernel)

private def box12112_31_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram847_right.bind (run row12112Orientation.signs 27 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5a1947283b563b2639162b5326532b1326132513292712130))).map Grid.toRows)
private def box12112_31_gram849_run0 : Option (Grid 12) := box12112_31_gram849_run0Rows.map Grid.ofRows
private theorem box12112_31_gram849_run0_eq : (box12112_31_gram847_right.bind (run row12112Orientation.signs 27 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5a1947283b563b2639162b5326532b1326132513292712130)) = box12112_31_gram849_run0 := by decide +kernel

private theorem box12112_31_gram849_run : box12112_31_gram847_right.bind (run row12112Orientation.signs 27 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5a1947283b563b2639162b5326532b1326132513292712130) = box12112_31_gram849_run0 :=
  box12112_31_gram849_run0_eq

def box12112_31_gram849 : Tree 12 := .close 27 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5a1947283b563b2639162b5326532b1326132513292712130
private theorem box12112_31_gram849_checked : box12112_31_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram847_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram849_run (by decide +kernel)

def box12112_31_gram847 : Tree 12 := .split 14 0xb372b263b372a8b5b863b563b263b063b37271327283b2635082b372 2 3 (48142616650169) box12112_31_gram848 box12112_31_gram849
private theorem box12112_31_gram847_checked : box12112_31_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram846_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram847_run box12112_31_gram847_left_eq box12112_31_gram847_right_eq box12112_31_gram848_checked box12112_31_gram849_checked

private def box12112_31_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram846_right.bind (run row12112Orientation.signs 20 0x51baa1b8a186a8b5b1a5b863b563b372b172a632653281327132513253867283b2638163b3728632))).map Grid.toRows)
private def box12112_31_gram850_run0 : Option (Grid 12) := box12112_31_gram850_run0Rows.map Grid.ofRows
private theorem box12112_31_gram850_run0_eq : (box12112_31_gram846_right.bind (run row12112Orientation.signs 20 0x51baa1b8a186a8b5b1a5b863b563b372b172a632653281327132513253867283b2638163b3728632)) = box12112_31_gram850_run0 := by decide +kernel

private theorem box12112_31_gram850_run : box12112_31_gram846_right.bind (run row12112Orientation.signs 20 0x51baa1b8a186a8b5b1a5b863b563b372b172a632653281327132513253867283b2638163b3728632) = box12112_31_gram850_run0 :=
  box12112_31_gram850_run0_eq

def box12112_31_gram850 : Tree 12 := .close 20 0x51baa1b8a186a8b5b1a5b863b563b372b172a632653281327132513253867283b2638163b3728632
private theorem box12112_31_gram850_checked : box12112_31_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram846_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram850_run (by decide +kernel)

def box12112_31_gram846 : Tree 12 := .split 10 0xb263b37272857563726376838652653261326032 2 8 (-131267027983806) box12112_31_gram847 box12112_31_gram850
private theorem box12112_31_gram846_checked : box12112_31_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram845_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram846_run box12112_31_gram846_left_eq box12112_31_gram846_right_eq box12112_31_gram847_checked box12112_31_gram850_checked

private def box12112_31_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram845_right.bind (run row12112Orientation.signs 13 0xb3728673b263b37276327283b263b37272857563b26372637683))).map Grid.toRows)
private def box12112_31_gram851_run0 : Option (Grid 12) := box12112_31_gram851_run0Rows.map Grid.ofRows
private theorem box12112_31_gram851_run0_eq : (box12112_31_gram845_right.bind (run row12112Orientation.signs 13 0xb3728673b263b37276327283b263b37272857563b26372637683)) = box12112_31_gram851_run0 := by decide +kernel

private theorem box12112_31_gram851_run : box12112_31_gram845_right.bind (run row12112Orientation.signs 13 0xb3728673b263b37276327283b263b37272857563b26372637683) = box12112_31_gram851_run0 :=
  box12112_31_gram851_run0_eq

private def box12112_31_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram851_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram851_left : Option (Grid 12) := box12112_31_gram851_leftRows.map Grid.ofRows
private theorem box12112_31_gram851_left_eq : splitChild? row12112Orientation.signs box12112_31_gram851_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram851_left := by decide +kernel

private def box12112_31_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram851_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram851_right : Option (Grid 12) := box12112_31_gram851_rightRows.map Grid.ofRows
private theorem box12112_31_gram851_right_eq : splitChild? row12112Orientation.signs box12112_31_gram851_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram851_right := by decide +kernel

private def box12112_31_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram851_left.bind (run row12112Orientation.signs 3 0xb3729286b263))).map Grid.toRows)
private def box12112_31_gram852_run0 : Option (Grid 12) := box12112_31_gram852_run0Rows.map Grid.ofRows
private theorem box12112_31_gram852_run0_eq : (box12112_31_gram851_left.bind (run row12112Orientation.signs 3 0xb3729286b263)) = box12112_31_gram852_run0 := by decide +kernel

private theorem box12112_31_gram852_run : box12112_31_gram851_left.bind (run row12112Orientation.signs 3 0xb3729286b263) = box12112_31_gram852_run0 :=
  box12112_31_gram852_run0_eq

private def box12112_31_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram852_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram852_left : Option (Grid 12) := box12112_31_gram852_leftRows.map Grid.ofRows
private theorem box12112_31_gram852_left_eq : splitChild? row12112Orientation.signs box12112_31_gram852_run0 0 0 2 3 (48142616650169) false = box12112_31_gram852_left := by decide +kernel

private def box12112_31_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram852_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram852_right : Option (Grid 12) := box12112_31_gram852_rightRows.map Grid.ofRows
private theorem box12112_31_gram852_right_eq : splitChild? row12112Orientation.signs box12112_31_gram852_run0 0 0 2 3 (48142616650169) true = box12112_31_gram852_right := by decide +kernel

private def box12112_31_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram852_left.bind (run row12112Orientation.signs 20 0xb1a5b563b372b172a152653271325132a2b85386a8b5a1947283b873b36291628632b53261322130))).map Grid.toRows)
private def box12112_31_gram853_run0 : Option (Grid 12) := box12112_31_gram853_run0Rows.map Grid.ofRows
private theorem box12112_31_gram853_run0_eq : (box12112_31_gram852_left.bind (run row12112Orientation.signs 20 0xb1a5b563b372b172a152653271325132a2b85386a8b5a1947283b873b36291628632b53261322130)) = box12112_31_gram853_run0 := by decide +kernel

private theorem box12112_31_gram853_run : box12112_31_gram852_left.bind (run row12112Orientation.signs 20 0xb1a5b563b372b172a152653271325132a2b85386a8b5a1947283b873b36291628632b53261322130) = box12112_31_gram853_run0 :=
  box12112_31_gram853_run0_eq

def box12112_31_gram853 : Tree 12 := .close 20 0xb1a5b563b372b172a152653271325132a2b85386a8b5a1947283b873b36291628632b53261322130
private theorem box12112_31_gram853_checked : box12112_31_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram852_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram853_run (by decide +kernel)

private def box12112_31_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram852_right.bind (run row12112Orientation.signs 32 0xb142b43242b143914251325151ba54969586b1a591a48673b563b263b3729362a1527632b132a2b19271b321b1a5a1947283b563b2639162b5326532b1327132613251322130))).map Grid.toRows)
private def box12112_31_gram854_run0 : Option (Grid 12) := box12112_31_gram854_run0Rows.map Grid.ofRows
private theorem box12112_31_gram854_run0_eq : (box12112_31_gram852_right.bind (run row12112Orientation.signs 32 0xb142b43242b143914251325151ba54969586b1a591a48673b563b263b3729362a1527632b132a2b19271b321b1a5a1947283b563b2639162b5326532b1327132613251322130)) = box12112_31_gram854_run0 := by decide +kernel

private def box12112_31_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram854_run0.bind (run row12112Orientation.signs 3 0xb142b43242b1))).map Grid.toRows)
private def box12112_31_gram854_run32 : Option (Grid 12) := box12112_31_gram854_run32Rows.map Grid.ofRows
private theorem box12112_31_gram854_run32_eq : (box12112_31_gram854_run0.bind (run row12112Orientation.signs 3 0xb142b43242b1)) = box12112_31_gram854_run32 := by decide +kernel

private theorem box12112_31_gram854_run : box12112_31_gram852_right.bind (run row12112Orientation.signs 35 0xb142b43242b143914251325151ba54969586b1a591a48673b563b263b3729362a1527632b132a2b19271b321b1a5a1947283b563b2639162b5326532b1327132613251322130) = box12112_31_gram854_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb142b43242b143914251325151ba54969586b1a591a48673b563b263b3729362a1527632b132a2b19271b321b1a5a1947283b563b2639162b5326532b1327132613251322130 box12112_31_gram854_run0_eq (box12112_31_gram854_run32_eq)

def box12112_31_gram854 : Tree 12 := .close 35 0xb142b43242b143914251325151ba54969586b1a591a48673b563b263b3729362a1527632b132a2b19271b321b1a5a1947283b563b2639162b5326532b1327132613251322130
private theorem box12112_31_gram854_checked : box12112_31_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram852_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram854_run (by decide +kernel)

def box12112_31_gram852 : Tree 12 := .split 3 0xb3729286b263 2 3 (48142616650169) box12112_31_gram853 box12112_31_gram854
private theorem box12112_31_gram852_checked : box12112_31_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram851_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram852_run box12112_31_gram852_left_eq box12112_31_gram852_right_eq box12112_31_gram853_checked box12112_31_gram854_checked

private def box12112_31_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram851_right.bind (run row12112Orientation.signs 28 0xb194b963b4a2b372b17291729362713242b121304297b9869786928632867465a26576837283b8637563b26382636582638253828632b132))).map Grid.toRows)
private def box12112_31_gram855_run0 : Option (Grid 12) := box12112_31_gram855_run0Rows.map Grid.ofRows
private theorem box12112_31_gram855_run0_eq : (box12112_31_gram851_right.bind (run row12112Orientation.signs 28 0xb194b963b4a2b372b17291729362713242b121304297b9869786928632867465a26576837283b8637563b26382636582638253828632b132)) = box12112_31_gram855_run0 := by decide +kernel

private theorem box12112_31_gram855_run : box12112_31_gram851_right.bind (run row12112Orientation.signs 28 0xb194b963b4a2b372b17291729362713242b121304297b9869786928632867465a26576837283b8637563b26382636582638253828632b132) = box12112_31_gram855_run0 :=
  box12112_31_gram855_run0_eq

def box12112_31_gram855 : Tree 12 := .close 28 0xb194b963b4a2b372b17291729362713242b121304297b9869786928632867465a26576837283b8637563b26382636582638253828632b132
private theorem box12112_31_gram855_checked : box12112_31_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram851_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram855_run (by decide +kernel)

def box12112_31_gram851 : Tree 12 := .split 13 0xb3728673b263b37276327283b263b37272857563b26372637683 2 8 (-131267027983806) box12112_31_gram852 box12112_31_gram855
private theorem box12112_31_gram851_checked : box12112_31_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram845_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram851_run box12112_31_gram851_left_eq box12112_31_gram851_right_eq box12112_31_gram852_checked box12112_31_gram855_checked

def box12112_31_gram845 : Tree 12 := .split 1 0x2130 3 6 (57385793225457) box12112_31_gram846 box12112_31_gram851
private theorem box12112_31_gram845_checked : box12112_31_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram843_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram845_run box12112_31_gram845_left_eq box12112_31_gram845_right_eq box12112_31_gram846_checked box12112_31_gram851_checked

def box12112_31_gram843 : Tree 12 := .split 3 0xb173b2637285 2 3 (42237112476109) box12112_31_gram844 box12112_31_gram845
theorem box12112_31_gram843_checked : box12112_31_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram803_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram843_run box12112_31_gram843_left_eq box12112_31_gram843_right_eq box12112_31_gram844_checked box12112_31_gram845_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
