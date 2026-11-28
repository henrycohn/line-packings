module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram501_right.bind (run row12112Orientation.signs 18 0x421032102130321021303210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_11_gram547_run0 : Option (Grid 12) := box12112_11_gram547_run0Rows.map Grid.ofRows
private theorem box12112_11_gram547_run0_eq : (box12112_11_gram501_right.bind (run row12112Orientation.signs 18 0x421032102130321021303210213032102130321021303210213061203210425372302130)) = box12112_11_gram547_run0 := by decide +kernel

private theorem box12112_11_gram547_run : box12112_11_gram501_right.bind (run row12112Orientation.signs 18 0x421032102130321021303210213032102130321021303210213061203210425372302130) = box12112_11_gram547_run0 :=
  box12112_11_gram547_run0_eq

private def box12112_11_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram547_run0 0 0 3 6 (61910807446432) false).map Grid.toRows)
private def box12112_11_gram547_left : Option (Grid 12) := box12112_11_gram547_leftRows.map Grid.ofRows
private theorem box12112_11_gram547_left_eq : splitChild? row12112Orientation.signs box12112_11_gram547_run0 0 0 3 6 (61910807446432) false = box12112_11_gram547_left := by decide +kernel

private def box12112_11_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram547_run0 0 0 3 6 (61910807446432) true).map Grid.toRows)
private def box12112_11_gram547_right : Option (Grid 12) := box12112_11_gram547_rightRows.map Grid.ofRows
private theorem box12112_11_gram547_right_eq : splitChild? row12112Orientation.signs box12112_11_gram547_run0 0 0 3 6 (61910807446432) true = box12112_11_gram547_right := by decide +kernel

private def box12112_11_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram547_left.bind (run row12112Orientation.signs 6 0x513251205062865265326032))).map Grid.toRows)
private def box12112_11_gram548_run0 : Option (Grid 12) := box12112_11_gram548_run0Rows.map Grid.ofRows
private theorem box12112_11_gram548_run0_eq : (box12112_11_gram547_left.bind (run row12112Orientation.signs 6 0x513251205062865265326032)) = box12112_11_gram548_run0 := by decide +kernel

private theorem box12112_11_gram548_run : box12112_11_gram547_left.bind (run row12112Orientation.signs 6 0x513251205062865265326032) = box12112_11_gram548_run0 :=
  box12112_11_gram548_run0_eq

private def box12112_11_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram548_run0 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram548_left : Option (Grid 12) := box12112_11_gram548_leftRows.map Grid.ofRows
private theorem box12112_11_gram548_left_eq : splitChild? row12112Orientation.signs box12112_11_gram548_run0 0 0 2 8 (-66143816184665) false = box12112_11_gram548_left := by decide +kernel

private def box12112_11_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram548_run0 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram548_right : Option (Grid 12) := box12112_11_gram548_rightRows.map Grid.ofRows
private theorem box12112_11_gram548_right_eq : splitChild? row12112Orientation.signs box12112_11_gram548_run0 0 0 2 8 (-66143816184665) true = box12112_11_gram548_right := by decide +kernel

private def box12112_11_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram548_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_11_gram549_run0 : Option (Grid 12) := box12112_11_gram549_run0Rows.map Grid.ofRows
private theorem box12112_11_gram549_run0_eq : (box12112_11_gram548_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_11_gram549_run0 := by decide +kernel

private theorem box12112_11_gram549_run : box12112_11_gram548_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_11_gram549_run0 :=
  box12112_11_gram549_run0_eq

private def box12112_11_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram549_run0 0 0 3 6 (37895192257486) false).map Grid.toRows)
private def box12112_11_gram549_left : Option (Grid 12) := box12112_11_gram549_leftRows.map Grid.ofRows
private theorem box12112_11_gram549_left_eq : splitChild? row12112Orientation.signs box12112_11_gram549_run0 0 0 3 6 (37895192257486) false = box12112_11_gram549_left := by decide +kernel

private def box12112_11_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram549_run0 0 0 3 6 (37895192257486) true).map Grid.toRows)
private def box12112_11_gram549_right : Option (Grid 12) := box12112_11_gram549_rightRows.map Grid.ofRows
private theorem box12112_11_gram549_right_eq : splitChild? row12112Orientation.signs box12112_11_gram549_run0 0 0 3 6 (37895192257486) true = box12112_11_gram549_right := by decide +kernel

private def box12112_11_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram549_left.bind (run row12112Orientation.signs 3 0xb263b1626130))).map Grid.toRows)
private def box12112_11_gram550_run0 : Option (Grid 12) := box12112_11_gram550_run0Rows.map Grid.ofRows
private theorem box12112_11_gram550_run0_eq : (box12112_11_gram549_left.bind (run row12112Orientation.signs 3 0xb263b1626130)) = box12112_11_gram550_run0 := by decide +kernel

private theorem box12112_11_gram550_run : box12112_11_gram549_left.bind (run row12112Orientation.signs 3 0xb263b1626130) = box12112_11_gram550_run0 :=
  box12112_11_gram550_run0_eq

private def box12112_11_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram550_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram550_left : Option (Grid 12) := box12112_11_gram550_leftRows.map Grid.ofRows
private theorem box12112_11_gram550_left_eq : splitChild? row12112Orientation.signs box12112_11_gram550_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram550_left := by decide +kernel

private def box12112_11_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram550_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram550_right : Option (Grid 12) := box12112_11_gram550_rightRows.map Grid.ofRows
private theorem box12112_11_gram550_right_eq : splitChild? row12112Orientation.signs box12112_11_gram550_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram550_right := by decide +kernel

private def box12112_11_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram550_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_11_gram551_run0 : Option (Grid 12) := box12112_11_gram551_run0Rows.map Grid.ofRows
private theorem box12112_11_gram551_run0_eq : (box12112_11_gram550_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_11_gram551_run0 := by decide +kernel

private theorem box12112_11_gram551_run : box12112_11_gram550_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_11_gram551_run0 :=
  box12112_11_gram551_run0_eq

private def box12112_11_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram551_run0 0 0 3 6 (25887384663013) false).map Grid.toRows)
private def box12112_11_gram551_left : Option (Grid 12) := box12112_11_gram551_leftRows.map Grid.ofRows
private theorem box12112_11_gram551_left_eq : splitChild? row12112Orientation.signs box12112_11_gram551_run0 0 0 3 6 (25887384663013) false = box12112_11_gram551_left := by decide +kernel

private def box12112_11_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram551_run0 0 0 3 6 (25887384663013) true).map Grid.toRows)
private def box12112_11_gram551_right : Option (Grid 12) := box12112_11_gram551_rightRows.map Grid.ofRows
private theorem box12112_11_gram551_right_eq : splitChild? row12112Orientation.signs box12112_11_gram551_run0 0 0 3 6 (25887384663013) true = box12112_11_gram551_right := by decide +kernel

private def box12112_11_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram551_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b2637263b3727683b263b372b263b372b26372638690b3767683806386908063869080638690806390718690706390717683918370639362906286327632653261326032))).map Grid.toRows)
private def box12112_11_gram552_run0 : Option (Grid 12) := box12112_11_gram552_run0Rows.map Grid.ofRows
private theorem box12112_11_gram552_run0_eq : (box12112_11_gram551_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b2637263b3727683b263b372b263b372b26372638690b3767683806386908063869080638690806390718690706390717683918370639362906286327632653261326032)) = box12112_11_gram552_run0 := by decide +kernel

private def box12112_11_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram552_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637263))).map Grid.toRows)
private def box12112_11_gram552_run32 : Option (Grid 12) := box12112_11_gram552_run32Rows.map Grid.ofRows
private theorem box12112_11_gram552_run32_eq : (box12112_11_gram552_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637263)) = box12112_11_gram552_run32 := by decide +kernel

private theorem box12112_11_gram552_run : box12112_11_gram551_left.bind (run row12112Orientation.signs 38 0xb263b372b263b372b2637263b3727683b263b372b263b372b26372638690b3767683806386908063869080638690806390718690706390717683918370639362906286327632653261326032) = box12112_11_gram552_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263b372b263b372b2637263b3727683b263b372b263b372b26372638690b3767683806386908063869080638690806390718690706390717683918370639362906286327632653261326032 box12112_11_gram552_run0_eq (box12112_11_gram552_run32_eq)

private def box12112_11_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram552_run32 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram552_left : Option (Grid 12) := box12112_11_gram552_leftRows.map Grid.ofRows
private theorem box12112_11_gram552_left_eq : splitChild? row12112Orientation.signs box12112_11_gram552_run32 0 0 2 8 (-101108986783526) false = box12112_11_gram552_left := by decide +kernel

private def box12112_11_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram552_run32 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram552_right : Option (Grid 12) := box12112_11_gram552_rightRows.map Grid.ofRows
private theorem box12112_11_gram552_right_eq : splitChild? row12112Orientation.signs box12112_11_gram552_run32 0 0 2 8 (-101108986783526) true = box12112_11_gram552_right := by decide +kernel

private def box12112_11_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram552_left.bind (run row12112Orientation.signs 23 0x60434362649143914031619881939183816386929382936243919271928672839183936286328132713292718130))).map Grid.toRows)
private def box12112_11_gram553_run0 : Option (Grid 12) := box12112_11_gram553_run0Rows.map Grid.ofRows
private theorem box12112_11_gram553_run0_eq : (box12112_11_gram552_left.bind (run row12112Orientation.signs 23 0x60434362649143914031619881939183816386929382936243919271928672839183936286328132713292718130)) = box12112_11_gram553_run0 := by decide +kernel

private theorem box12112_11_gram553_run : box12112_11_gram552_left.bind (run row12112Orientation.signs 23 0x60434362649143914031619881939183816386929382936243919271928672839183936286328132713292718130) = box12112_11_gram553_run0 :=
  box12112_11_gram553_run0_eq

def box12112_11_gram553 : Tree 12 := .close 23 0x60434362649143914031619881939183816386929382936243919271928672839183936286328132713292718130
private theorem box12112_11_gram553_checked : box12112_11_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram553_run (by decide +kernel)

private def box12112_11_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram552_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a1949183b563b2635182b372b172936281327132927181307283b263806365825382b3728632))).map Grid.toRows)
private def box12112_11_gram554_run0 : Option (Grid 12) := box12112_11_gram554_run0Rows.map Grid.ofRows
private theorem box12112_11_gram554_run0_eq : (box12112_11_gram552_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a1949183b563b2635182b372b172936281327132927181307283b263806365825382b3728632)) = box12112_11_gram554_run0 := by decide +kernel

private theorem box12112_11_gram554_run : box12112_11_gram552_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a1949183b563b2635182b372b172936281327132927181307283b263806365825382b3728632) = box12112_11_gram554_run0 :=
  box12112_11_gram554_run0_eq

def box12112_11_gram554 : Tree 12 := .close 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a1949183b563b2635182b372b172936281327132927181307283b263806365825382b3728632
private theorem box12112_11_gram554_checked : box12112_11_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram554_run (by decide +kernel)

def box12112_11_gram552 : Tree 12 := .split 38 0xb263b372b263b372b2637263b3727683b263b372b263b372b26372638690b3767683806386908063869080638690806390718690706390717683918370639362906286327632653261326032 2 8 (-101108986783526) box12112_11_gram553 box12112_11_gram554
private theorem box12112_11_gram552_checked : box12112_11_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram551_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram552_run box12112_11_gram552_left_eq box12112_11_gram552_right_eq box12112_11_gram553_checked box12112_11_gram554_checked

private def box12112_11_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram551_right.bind (run row12112Orientation.signs 27 0xb2637263b3727683b263b372b263b3728690b26372638063b37676838690806386908063869090717063768391839362906265326032))).map Grid.toRows)
private def box12112_11_gram555_run0 : Option (Grid 12) := box12112_11_gram555_run0Rows.map Grid.ofRows
private theorem box12112_11_gram555_run0_eq : (box12112_11_gram551_right.bind (run row12112Orientation.signs 27 0xb2637263b3727683b263b372b263b3728690b26372638063b37676838690806386908063869090717063768391839362906265326032)) = box12112_11_gram555_run0 := by decide +kernel

private theorem box12112_11_gram555_run : box12112_11_gram551_right.bind (run row12112Orientation.signs 27 0xb2637263b3727683b263b372b263b3728690b26372638063b37676838690806386908063869090717063768391839362906265326032) = box12112_11_gram555_run0 :=
  box12112_11_gram555_run0_eq

private def box12112_11_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram555_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram555_left : Option (Grid 12) := box12112_11_gram555_leftRows.map Grid.ofRows
private theorem box12112_11_gram555_left_eq : splitChild? row12112Orientation.signs box12112_11_gram555_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram555_left := by decide +kernel

private def box12112_11_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram555_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram555_right : Option (Grid 12) := box12112_11_gram555_rightRows.map Grid.ofRows
private theorem box12112_11_gram555_right_eq : splitChild? row12112Orientation.signs box12112_11_gram555_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram555_right := by decide +kernel

private def box12112_11_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram555_left.bind (run row12112Orientation.signs 26 0x63216194643243214210429692864031869064808063439190714031869070639362439192719071768391839362863281329271))).map Grid.toRows)
private def box12112_11_gram556_run0 : Option (Grid 12) := box12112_11_gram556_run0Rows.map Grid.ofRows
private theorem box12112_11_gram556_run0_eq : (box12112_11_gram555_left.bind (run row12112Orientation.signs 26 0x63216194643243214210429692864031869064808063439190714031869070639362439192719071768391839362863281329271)) = box12112_11_gram556_run0 := by decide +kernel

private theorem box12112_11_gram556_run : box12112_11_gram555_left.bind (run row12112Orientation.signs 26 0x63216194643243214210429692864031869064808063439190714031869070639362439192719071768391839362863281329271) = box12112_11_gram556_run0 :=
  box12112_11_gram556_run0_eq

def box12112_11_gram556 : Tree 12 := .close 26 0x63216194643243214210429692864031869064808063439190714031869070639362439192719071768391839362863281329271
private theorem box12112_11_gram556_checked : box12112_11_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram555_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram556_run (by decide +kernel)

private def box12112_11_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram555_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a1947183b26391825182b372813281307283b263806365825382b3728632))).map Grid.toRows)
private def box12112_11_gram557_run0 : Option (Grid 12) := box12112_11_gram557_run0Rows.map Grid.ofRows
private theorem box12112_11_gram557_run0_eq : (box12112_11_gram555_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a1947183b26391825182b372813281307283b263806365825382b3728632)) = box12112_11_gram557_run0 := by decide +kernel

private theorem box12112_11_gram557_run : box12112_11_gram555_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a1947183b26391825182b372813281307283b263806365825382b3728632) = box12112_11_gram557_run0 :=
  box12112_11_gram557_run0_eq

def box12112_11_gram557 : Tree 12 := .close 20 0x21b7b1a5b563b263b372a1947183b26391825182b372813281307283b263806365825382b3728632
private theorem box12112_11_gram557_checked : box12112_11_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram555_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram557_run (by decide +kernel)

def box12112_11_gram555 : Tree 12 := .split 27 0xb2637263b3727683b263b372b263b3728690b26372638063b37676838690806386908063869090717063768391839362906265326032 2 8 (-101108986783526) box12112_11_gram556 box12112_11_gram557
private theorem box12112_11_gram555_checked : box12112_11_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram551_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram555_run box12112_11_gram555_left_eq box12112_11_gram555_right_eq box12112_11_gram556_checked box12112_11_gram557_checked

def box12112_11_gram551 : Tree 12 := .split 2 0x72838132 3 6 (25887384663013) box12112_11_gram552 box12112_11_gram555
private theorem box12112_11_gram551_checked : box12112_11_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram550_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram551_run box12112_11_gram551_left_eq box12112_11_gram551_right_eq box12112_11_gram552_checked box12112_11_gram555_checked

private def box12112_11_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram550_right.bind (run row12112Orientation.signs 32 0xb387b87343b2b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b3728632b263b372865265325032428572835382918251828132))).map Grid.toRows)
private def box12112_11_gram558_run0 : Option (Grid 12) := box12112_11_gram558_run0Rows.map Grid.ofRows
private theorem box12112_11_gram558_run0_eq : (box12112_11_gram550_right.bind (run row12112Orientation.signs 32 0xb387b87343b2b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b3728632b263b372865265325032428572835382918251828132)) = box12112_11_gram558_run0 := by decide +kernel

private def box12112_11_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram558_run0.bind (run row12112Orientation.signs 19 0xb387b87343b2b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_11_gram558_run32 : Option (Grid 12) := box12112_11_gram558_run32Rows.map Grid.ofRows
private theorem box12112_11_gram558_run32_eq : (box12112_11_gram558_run0.bind (run row12112Orientation.signs 19 0xb387b87343b2b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873)) = box12112_11_gram558_run32 := by decide +kernel

private theorem box12112_11_gram558_run : box12112_11_gram550_right.bind (run row12112Orientation.signs 51 0xb387b87343b2b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b3728632b263b372865265325032428572835382918251828132) = box12112_11_gram558_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb387b87343b2b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b3728632b263b372865265325032428572835382918251828132 box12112_11_gram558_run0_eq (box12112_11_gram558_run32_eq)

private def box12112_11_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram558_run32 0 0 3 6 (25887384663013) false).map Grid.toRows)
private def box12112_11_gram558_left : Option (Grid 12) := box12112_11_gram558_leftRows.map Grid.ofRows
private theorem box12112_11_gram558_left_eq : splitChild? row12112Orientation.signs box12112_11_gram558_run32 0 0 3 6 (25887384663013) false = box12112_11_gram558_left := by decide +kernel

private def box12112_11_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram558_run32 0 0 3 6 (25887384663013) true).map Grid.toRows)
private def box12112_11_gram558_right : Option (Grid 12) := box12112_11_gram558_rightRows.map Grid.ofRows
private theorem box12112_11_gram558_right_eq : splitChild? row12112Orientation.signs box12112_11_gram558_run32 0 0 3 6 (25887384663013) true = box12112_11_gram558_right := by decide +kernel

private def box12112_11_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram558_left.bind (run row12112Orientation.signs 6 0x306161946480806360324031))).map Grid.toRows)
private def box12112_11_gram559_run0 : Option (Grid 12) := box12112_11_gram559_run0Rows.map Grid.ofRows
private theorem box12112_11_gram559_run0_eq : (box12112_11_gram558_left.bind (run row12112Orientation.signs 6 0x306161946480806360324031)) = box12112_11_gram559_run0 := by decide +kernel

private theorem box12112_11_gram559_run : box12112_11_gram558_left.bind (run row12112Orientation.signs 6 0x306161946480806360324031) = box12112_11_gram559_run0 :=
  box12112_11_gram559_run0_eq

def box12112_11_gram559 : Tree 12 := .close 6 0x306161946480806360324031
private theorem box12112_11_gram559_checked : box12112_11_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram558_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram559_run (by decide +kernel)

private def box12112_11_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram558_right.bind (run row12112Orientation.signs 28 0x50baa086a865a6b3b563b063a352a6326532a250a32050baa2b8a0b8b387a3b65386a8b5b873b863b563b263b0638063863265326032a251))).map Grid.toRows)
private def box12112_11_gram560_run0 : Option (Grid 12) := box12112_11_gram560_run0Rows.map Grid.ofRows
private theorem box12112_11_gram560_run0_eq : (box12112_11_gram558_right.bind (run row12112Orientation.signs 28 0x50baa086a865a6b3b563b063a352a6326532a250a32050baa2b8a0b8b387a3b65386a8b5b873b863b563b263b0638063863265326032a251)) = box12112_11_gram560_run0 := by decide +kernel

private theorem box12112_11_gram560_run : box12112_11_gram558_right.bind (run row12112Orientation.signs 28 0x50baa086a865a6b3b563b063a352a6326532a250a32050baa2b8a0b8b387a3b65386a8b5b873b863b563b263b0638063863265326032a251) = box12112_11_gram560_run0 :=
  box12112_11_gram560_run0_eq

def box12112_11_gram560 : Tree 12 := .close 28 0x50baa086a865a6b3b563b063a352a6326532a250a32050baa2b8a0b8b387a3b65386a8b5b873b863b563b263b0638063863265326032a251
private theorem box12112_11_gram560_checked : box12112_11_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram558_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram560_run (by decide +kernel)

def box12112_11_gram558 : Tree 12 := .split 51 0xb387b87343b2b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b3728632b263b372865265325032428572835382918251828132 3 6 (25887384663013) box12112_11_gram559 box12112_11_gram560
private theorem box12112_11_gram558_checked : box12112_11_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram550_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram558_run box12112_11_gram558_left_eq box12112_11_gram558_right_eq box12112_11_gram559_checked box12112_11_gram560_checked

def box12112_11_gram550 : Tree 12 := .split 3 0xb263b1626130 2 8 (-89453929917239) box12112_11_gram551 box12112_11_gram558
private theorem box12112_11_gram550_checked : box12112_11_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram549_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram550_run box12112_11_gram550_left_eq box12112_11_gram550_right_eq box12112_11_gram551_checked box12112_11_gram558_checked

private def box12112_11_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram549_right.bind (run row12112Orientation.signs 7 0xb160b2639163b063936261326130))).map Grid.toRows)
private def box12112_11_gram561_run0 : Option (Grid 12) := box12112_11_gram561_run0Rows.map Grid.ofRows
private theorem box12112_11_gram561_run0_eq : (box12112_11_gram549_right.bind (run row12112Orientation.signs 7 0xb160b2639163b063936261326130)) = box12112_11_gram561_run0 := by decide +kernel

private theorem box12112_11_gram561_run : box12112_11_gram549_right.bind (run row12112Orientation.signs 7 0xb160b2639163b063936261326130) = box12112_11_gram561_run0 :=
  box12112_11_gram561_run0_eq

private def box12112_11_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram561_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram561_left : Option (Grid 12) := box12112_11_gram561_leftRows.map Grid.ofRows
private theorem box12112_11_gram561_left_eq : splitChild? row12112Orientation.signs box12112_11_gram561_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram561_left := by decide +kernel

private def box12112_11_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram561_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram561_right : Option (Grid 12) := box12112_11_gram561_rightRows.map Grid.ofRows
private theorem box12112_11_gram561_right_eq : splitChild? row12112Orientation.signs box12112_11_gram561_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram561_right := by decide +kernel

private theorem box12112_11_gram562_run : box12112_11_gram561_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram561_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram561_left

private def box12112_11_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram561_left 0 0 3 6 (49902999851959) false).map Grid.toRows)
private def box12112_11_gram562_left : Option (Grid 12) := box12112_11_gram562_leftRows.map Grid.ofRows
private theorem box12112_11_gram562_left_eq : splitChild? row12112Orientation.signs box12112_11_gram561_left 0 0 3 6 (49902999851959) false = box12112_11_gram562_left := by decide +kernel

private def box12112_11_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram561_left 0 0 3 6 (49902999851959) true).map Grid.toRows)
private def box12112_11_gram562_right : Option (Grid 12) := box12112_11_gram562_rightRows.map Grid.ofRows
private theorem box12112_11_gram562_right_eq : splitChild? row12112Orientation.signs box12112_11_gram561_left 0 0 3 6 (49902999851959) true = box12112_11_gram562_right := by decide +kernel

private def box12112_11_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram562_left.bind (run row12112Orientation.signs 20 0xb38780638690b8607683b06380638690b38780638690b86090717063768393629162906261326032))).map Grid.toRows)
private def box12112_11_gram563_run0 : Option (Grid 12) := box12112_11_gram563_run0Rows.map Grid.ofRows
private theorem box12112_11_gram563_run0_eq : (box12112_11_gram562_left.bind (run row12112Orientation.signs 20 0xb38780638690b8607683b06380638690b38780638690b86090717063768393629162906261326032)) = box12112_11_gram563_run0 := by decide +kernel

private theorem box12112_11_gram563_run : box12112_11_gram562_left.bind (run row12112Orientation.signs 20 0xb38780638690b8607683b06380638690b38780638690b86090717063768393629162906261326032) = box12112_11_gram563_run0 :=
  box12112_11_gram563_run0_eq

private def box12112_11_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram563_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram563_left : Option (Grid 12) := box12112_11_gram563_leftRows.map Grid.ofRows
private theorem box12112_11_gram563_left_eq : splitChild? row12112Orientation.signs box12112_11_gram563_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram563_left := by decide +kernel

private def box12112_11_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram563_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram563_right : Option (Grid 12) := box12112_11_gram563_rightRows.map Grid.ofRows
private theorem box12112_11_gram563_right_eq : splitChild? row12112Orientation.signs box12112_11_gram563_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram563_right := by decide +kernel

private def box12112_11_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram563_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b342432142304210b26372634063b3724031432142967683b2637263b3728690648042107683b26372638063b372403186907683b26372638063b3724391907186907683b263726380637063b3729362927190718690768372839183b26372638063863281328690))).map Grid.toRows)
private def box12112_11_gram564_run0 : Option (Grid 12) := box12112_11_gram564_run0Rows.map Grid.ofRows
private theorem box12112_11_gram564_run0_eq : (box12112_11_gram563_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b342432142304210b26372634063b3724031432142967683b2637263b3728690648042107683b26372638063b372403186907683b26372638063b3724391907186907683b263726380637063b3729362927190718690768372839183b26372638063863281328690)) = box12112_11_gram564_run0 := by decide +kernel

private def box12112_11_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram564_run0.bind (run row12112Orientation.signs 24 0x42b3b2634263b372b342432142304210b26372634063b3724031432142967683b2637263b3728690648042107683b263))).map Grid.toRows)
private def box12112_11_gram564_run32 : Option (Grid 12) := box12112_11_gram564_run32Rows.map Grid.ofRows
private theorem box12112_11_gram564_run32_eq : (box12112_11_gram564_run0.bind (run row12112Orientation.signs 24 0x42b3b2634263b372b342432142304210b26372634063b3724031432142967683b2637263b3728690648042107683b263)) = box12112_11_gram564_run32 := by decide +kernel

private theorem box12112_11_gram564_run : box12112_11_gram563_left.bind (run row12112Orientation.signs 56 0x42b3b2634263b372b342432142304210b26372634063b3724031432142967683b2637263b3728690648042107683b26372638063b372403186907683b26372638063b3724391907186907683b263726380637063b3729362927190718690768372839183b26372638063863281328690) = box12112_11_gram564_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x42b3b2634263b372b342432142304210b26372634063b3724031432142967683b2637263b3728690648042107683b26372638063b372403186907683b26372638063b3724391907186907683b263726380637063b3729362927190718690768372839183b26372638063863281328690 box12112_11_gram564_run0_eq (box12112_11_gram564_run32_eq)

def box12112_11_gram564 : Tree 12 := .close 56 0x42b3b2634263b372b342432142304210b26372634063b3724031432142967683b2637263b3728690648042107683b26372638063b372403186907683b26372638063b3724391907186907683b263726380637063b3729362927190718690768372839183b26372638063863281328690
private theorem box12112_11_gram564_checked : box12112_11_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram563_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram564_run (by decide +kernel)

private def box12112_11_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram563_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a1947183b26391825182b37281328130728372638063658253828632))).map Grid.toRows)
private def box12112_11_gram565_run0 : Option (Grid 12) := box12112_11_gram565_run0Rows.map Grid.ofRows
private theorem box12112_11_gram565_run0_eq : (box12112_11_gram563_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a1947183b26391825182b37281328130728372638063658253828632)) = box12112_11_gram565_run0 := by decide +kernel

private theorem box12112_11_gram565_run : box12112_11_gram563_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a1947183b26391825182b37281328130728372638063658253828632) = box12112_11_gram565_run0 :=
  box12112_11_gram565_run0_eq

def box12112_11_gram565 : Tree 12 := .close 19 0x21b7b1a5b563b263b372a1947183b26391825182b37281328130728372638063658253828632
private theorem box12112_11_gram565_checked : box12112_11_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram563_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram565_run (by decide +kernel)

def box12112_11_gram563 : Tree 12 := .split 20 0xb38780638690b8607683b06380638690b38780638690b86090717063768393629162906261326032 2 8 (-101108986783526) box12112_11_gram564 box12112_11_gram565
private theorem box12112_11_gram563_checked : box12112_11_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram562_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram563_run box12112_11_gram563_left_eq box12112_11_gram563_right_eq box12112_11_gram564_checked box12112_11_gram565_checked

private def box12112_11_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram562_right.bind (run row12112Orientation.signs 10 0x869090717063a194768393629162906261326032))).map Grid.toRows)
private def box12112_11_gram566_run0 : Option (Grid 12) := box12112_11_gram566_run0Rows.map Grid.ofRows
private theorem box12112_11_gram566_run0_eq : (box12112_11_gram562_right.bind (run row12112Orientation.signs 10 0x869090717063a194768393629162906261326032)) = box12112_11_gram566_run0 := by decide +kernel

private theorem box12112_11_gram566_run : box12112_11_gram562_right.bind (run row12112Orientation.signs 10 0x869090717063a194768393629162906261326032) = box12112_11_gram566_run0 :=
  box12112_11_gram566_run0_eq

private def box12112_11_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram566_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram566_left : Option (Grid 12) := box12112_11_gram566_leftRows.map Grid.ofRows
private theorem box12112_11_gram566_left_eq : splitChild? row12112Orientation.signs box12112_11_gram566_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram566_left := by decide +kernel

private def box12112_11_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram566_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram566_right : Option (Grid 12) := box12112_11_gram566_rightRows.map Grid.ofRows
private theorem box12112_11_gram566_right_eq : splitChild? row12112Orientation.signs box12112_11_gram566_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram566_right := by decide +kernel

private def box12112_11_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram566_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132))).map Grid.toRows)
private def box12112_11_gram567_run0 : Option (Grid 12) := box12112_11_gram567_run0Rows.map Grid.ofRows
private theorem box12112_11_gram567_run0_eq : (box12112_11_gram566_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132)) = box12112_11_gram567_run0 := by decide +kernel

private theorem box12112_11_gram567_run : box12112_11_gram566_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132) = box12112_11_gram567_run0 :=
  box12112_11_gram567_run0_eq

def box12112_11_gram567 : Tree 12 := .close 10 0x6194643040314321439193629271728391838132
private theorem box12112_11_gram567_checked : box12112_11_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram566_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram567_run (by decide +kernel)

private def box12112_11_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram566_right.bind (run row12112Orientation.signs 16 0x21b7b1a57183b563b2635182b37281328130b276768372838063658286327280))).map Grid.toRows)
private def box12112_11_gram568_run0 : Option (Grid 12) := box12112_11_gram568_run0Rows.map Grid.ofRows
private theorem box12112_11_gram568_run0_eq : (box12112_11_gram566_right.bind (run row12112Orientation.signs 16 0x21b7b1a57183b563b2635182b37281328130b276768372838063658286327280)) = box12112_11_gram568_run0 := by decide +kernel

private theorem box12112_11_gram568_run : box12112_11_gram566_right.bind (run row12112Orientation.signs 16 0x21b7b1a57183b563b2635182b37281328130b276768372838063658286327280) = box12112_11_gram568_run0 :=
  box12112_11_gram568_run0_eq

def box12112_11_gram568 : Tree 12 := .close 16 0x21b7b1a57183b563b2635182b37281328130b276768372838063658286327280
private theorem box12112_11_gram568_checked : box12112_11_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram566_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram568_run (by decide +kernel)

def box12112_11_gram566 : Tree 12 := .split 10 0x869090717063a194768393629162906261326032 2 8 (-101108986783526) box12112_11_gram567 box12112_11_gram568
private theorem box12112_11_gram566_checked : box12112_11_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram562_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram566_run box12112_11_gram566_left_eq box12112_11_gram566_right_eq box12112_11_gram567_checked box12112_11_gram568_checked

def box12112_11_gram562 : Tree 12 := .split 0 0x0 3 6 (49902999851959) box12112_11_gram563 box12112_11_gram566
private theorem box12112_11_gram562_checked : box12112_11_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram561_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram562_run box12112_11_gram562_left_eq box12112_11_gram562_right_eq box12112_11_gram563_checked box12112_11_gram566_checked

private def box12112_11_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram561_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b1b3875386b1a5a194b873b863b563b263b17291626532b387538692867183b873b863b2638163658263826182b372863286217283518286528132))).map Grid.toRows)
private def box12112_11_gram569_run0 : Option (Grid 12) := box12112_11_gram569_run0Rows.map Grid.ofRows
private theorem box12112_11_gram569_run0_eq : (box12112_11_gram561_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b1b3875386b1a5a194b873b863b563b263b17291626532b387538692867183b873b863b2638163658263826182b372863286217283518286528132)) = box12112_11_gram569_run0 := by decide +kernel

private def box12112_11_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram569_run0.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a25151bab1a5b563b263a1526532))).map Grid.toRows)
private def box12112_11_gram569_run32 : Option (Grid 12) := box12112_11_gram569_run32Rows.map Grid.ofRows
private theorem box12112_11_gram569_run32_eq : (box12112_11_gram569_run0.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a25151bab1a5b563b263a1526532)) = box12112_11_gram569_run32 := by decide +kernel

private theorem box12112_11_gram569_run : box12112_11_gram561_right.bind (run row12112Orientation.signs 42 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b1b3875386b1a5a194b873b863b563b263b17291626532b387538692867183b873b863b2638163658263826182b372863286217283518286528132) = box12112_11_gram569_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b1b3875386b1a5a194b873b863b563b263b17291626532b387538692867183b873b863b2638163658263826182b372863286217283518286528132 box12112_11_gram569_run0_eq (box12112_11_gram569_run32_eq)

def box12112_11_gram569 : Tree 12 := .close 42 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b1b3875386b1a5a194b873b863b563b263b17291626532b387538692867183b873b863b2638163658263826182b372863286217283518286528132
private theorem box12112_11_gram569_checked : box12112_11_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram569_run (by decide +kernel)

def box12112_11_gram561 : Tree 12 := .split 7 0xb160b2639163b063936261326130 2 8 (-89453929917239) box12112_11_gram562 box12112_11_gram569
private theorem box12112_11_gram561_checked : box12112_11_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram549_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram561_run box12112_11_gram561_left_eq box12112_11_gram561_right_eq box12112_11_gram562_checked box12112_11_gram569_checked

def box12112_11_gram549 : Tree 12 := .split 2 0x92717283 3 6 (37895192257486) box12112_11_gram550 box12112_11_gram561
private theorem box12112_11_gram549_checked : box12112_11_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram548_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram549_run box12112_11_gram549_left_eq box12112_11_gram549_right_eq box12112_11_gram550_checked box12112_11_gram561_checked

private def box12112_11_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram548_right.bind (run row12112Orientation.signs 19 0x7154748371838163548261825182748143817521842142857283826381636382618286528132))).map Grid.toRows)
private def box12112_11_gram570_run0 : Option (Grid 12) := box12112_11_gram570_run0Rows.map Grid.ofRows
private theorem box12112_11_gram570_run0_eq : (box12112_11_gram548_right.bind (run row12112Orientation.signs 19 0x7154748371838163548261825182748143817521842142857283826381636382618286528132)) = box12112_11_gram570_run0 := by decide +kernel

private theorem box12112_11_gram570_run : box12112_11_gram548_right.bind (run row12112Orientation.signs 19 0x7154748371838163548261825182748143817521842142857283826381636382618286528132) = box12112_11_gram570_run0 :=
  box12112_11_gram570_run0_eq

def box12112_11_gram570 : Tree 12 := .close 19 0x7154748371838163548261825182748143817521842142857283826381636382618286528132
private theorem box12112_11_gram570_checked : box12112_11_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram548_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram570_run (by decide +kernel)

def box12112_11_gram548 : Tree 12 := .split 6 0x513251205062865265326032 2 8 (-66143816184665) box12112_11_gram549 box12112_11_gram570
private theorem box12112_11_gram548_checked : box12112_11_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram547_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram548_run box12112_11_gram548_left_eq box12112_11_gram548_right_eq box12112_11_gram549_checked box12112_11_gram570_checked

private def box12112_11_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram547_right.bind (run row12112Orientation.signs 9 0x917090629021867392717263706361326032))).map Grid.toRows)
private def box12112_11_gram571_run0 : Option (Grid 12) := box12112_11_gram571_run0Rows.map Grid.ofRows
private theorem box12112_11_gram571_run0_eq : (box12112_11_gram547_right.bind (run row12112Orientation.signs 9 0x917090629021867392717263706361326032)) = box12112_11_gram571_run0 := by decide +kernel

private theorem box12112_11_gram571_run : box12112_11_gram547_right.bind (run row12112Orientation.signs 9 0x917090629021867392717263706361326032) = box12112_11_gram571_run0 :=
  box12112_11_gram571_run0_eq

private def box12112_11_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram571_run0 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram571_left : Option (Grid 12) := box12112_11_gram571_leftRows.map Grid.ofRows
private theorem box12112_11_gram571_left_eq : splitChild? row12112Orientation.signs box12112_11_gram571_run0 0 0 2 8 (-66143816184665) false = box12112_11_gram571_left := by decide +kernel

private def box12112_11_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram571_run0 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram571_right : Option (Grid 12) := box12112_11_gram571_rightRows.map Grid.ofRows
private theorem box12112_11_gram571_right_eq : splitChild? row12112Orientation.signs box12112_11_gram571_run0 0 0 2 8 (-66143816184665) true = box12112_11_gram571_right := by decide +kernel

private def box12112_11_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram571_left.bind (run row12112Orientation.signs 6 0x927191709021906292717283))).map Grid.toRows)
private def box12112_11_gram572_run0 : Option (Grid 12) := box12112_11_gram572_run0Rows.map Grid.ofRows
private theorem box12112_11_gram572_run0_eq : (box12112_11_gram571_left.bind (run row12112Orientation.signs 6 0x927191709021906292717283)) = box12112_11_gram572_run0 := by decide +kernel

private theorem box12112_11_gram572_run : box12112_11_gram571_left.bind (run row12112Orientation.signs 6 0x927191709021906292717283) = box12112_11_gram572_run0 :=
  box12112_11_gram572_run0_eq

private def box12112_11_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram572_run0 0 0 3 6 (85926422635378) false).map Grid.toRows)
private def box12112_11_gram572_left : Option (Grid 12) := box12112_11_gram572_leftRows.map Grid.ofRows
private theorem box12112_11_gram572_left_eq : splitChild? row12112Orientation.signs box12112_11_gram572_run0 0 0 3 6 (85926422635378) false = box12112_11_gram572_left := by decide +kernel

private def box12112_11_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram572_run0 0 0 3 6 (85926422635378) true).map Grid.toRows)
private def box12112_11_gram572_right : Option (Grid 12) := box12112_11_gram572_rightRows.map Grid.ofRows
private theorem box12112_11_gram572_right_eq : splitChild? row12112Orientation.signs box12112_11_gram572_run0 0 0 3 6 (85926422635378) true = box12112_11_gram572_right := by decide +kernel

private def box12112_11_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram572_left.bind (run row12112Orientation.signs 26 0x61946432426164214321423042966194403143216430423040314321421043914031936243919271726393627683916261326032))).map Grid.toRows)
private def box12112_11_gram573_run0 : Option (Grid 12) := box12112_11_gram573_run0Rows.map Grid.ofRows
private theorem box12112_11_gram573_run0_eq : (box12112_11_gram572_left.bind (run row12112Orientation.signs 26 0x61946432426164214321423042966194403143216430423040314321421043914031936243919271726393627683916261326032)) = box12112_11_gram573_run0 := by decide +kernel

private theorem box12112_11_gram573_run : box12112_11_gram572_left.bind (run row12112Orientation.signs 26 0x61946432426164214321423042966194403143216430423040314321421043914031936243919271726393627683916261326032) = box12112_11_gram573_run0 :=
  box12112_11_gram573_run0_eq

def box12112_11_gram573 : Tree 12 := .close 26 0x61946432426164214321423042966194403143216430423040314321421043914031936243919271726393627683916261326032
private theorem box12112_11_gram573_checked : box12112_11_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram573_run (by decide +kernel)

private def box12112_11_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram572_right.bind (run row12112Orientation.signs 32 0xb142b132b241b4214230b387b1a4b8734263b172b342a142b432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032))).map Grid.toRows)
private def box12112_11_gram574_run0 : Option (Grid 12) := box12112_11_gram574_run0Rows.map Grid.ofRows
private theorem box12112_11_gram574_run0_eq : (box12112_11_gram572_right.bind (run row12112Orientation.signs 32 0xb142b132b241b4214230b387b1a4b8734263b172b342a142b432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032)) = box12112_11_gram574_run0 := by decide +kernel

private def box12112_11_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram574_run0.bind (run row12112Orientation.signs 13 0xb142b132b241b4214230b387b1a4b8734263b172b342a142b432))).map Grid.toRows)
private def box12112_11_gram574_run32 : Option (Grid 12) := box12112_11_gram574_run32Rows.map Grid.ofRows
private theorem box12112_11_gram574_run32_eq : (box12112_11_gram574_run0.bind (run row12112Orientation.signs 13 0xb142b132b241b4214230b387b1a4b8734263b172b342a142b432)) = box12112_11_gram574_run32 := by decide +kernel

private theorem box12112_11_gram574_run : box12112_11_gram572_right.bind (run row12112Orientation.signs 45 0xb142b132b241b4214230b387b1a4b8734263b172b342a142b432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032) = box12112_11_gram574_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb142b132b241b4214230b387b1a4b8734263b172b342a142b432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032 box12112_11_gram574_run0_eq (box12112_11_gram574_run32_eq)

def box12112_11_gram574 : Tree 12 := .close 45 0xb142b132b241b4214230b387b1a4b8734263b172b342a142b432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032
private theorem box12112_11_gram574_checked : box12112_11_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram574_run (by decide +kernel)

def box12112_11_gram572 : Tree 12 := .split 6 0x927191709021906292717283 3 6 (85926422635378) box12112_11_gram573 box12112_11_gram574
private theorem box12112_11_gram572_checked : box12112_11_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram572_run box12112_11_gram572_left_eq box12112_11_gram572_right_eq box12112_11_gram573_checked box12112_11_gram574_checked

private def box12112_11_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram571_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_11_gram575_run0 : Option (Grid 12) := box12112_11_gram575_run0Rows.map Grid.ofRows
private theorem box12112_11_gram575_run0_eq : (box12112_11_gram571_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_11_gram575_run0 := by decide +kernel

private theorem box12112_11_gram575_run : box12112_11_gram571_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_11_gram575_run0 :=
  box12112_11_gram575_run0_eq

def box12112_11_gram575 : Tree 12 := .close 3 0x816286328132
private theorem box12112_11_gram575_checked : box12112_11_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram571_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram575_run (by decide +kernel)

def box12112_11_gram571 : Tree 12 := .split 9 0x917090629021867392717263706361326032 2 8 (-66143816184665) box12112_11_gram572 box12112_11_gram575
private theorem box12112_11_gram571_checked : box12112_11_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram547_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram571_run box12112_11_gram571_left_eq box12112_11_gram571_right_eq box12112_11_gram572_checked box12112_11_gram575_checked

def box12112_11_gram547 : Tree 12 := .split 18 0x421032102130321021303210213032102130321021303210213061203210425372302130 3 6 (61910807446432) box12112_11_gram548 box12112_11_gram571
theorem box12112_11_gram547_checked : box12112_11_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram501_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram547_run box12112_11_gram547_left_eq box12112_11_gram547_right_eq box12112_11_gram548_checked box12112_11_gram571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
