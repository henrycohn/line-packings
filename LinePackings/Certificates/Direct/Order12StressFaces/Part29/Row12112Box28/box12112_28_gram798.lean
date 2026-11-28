module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram764_right.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_28_gram798_run0 : Option (Grid 12) := box12112_28_gram798_run0Rows.map Grid.ofRows
private theorem box12112_28_gram798_run0_eq : (box12112_28_gram764_right.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_28_gram798_run0 := by decide +kernel

private theorem box12112_28_gram798_run : box12112_28_gram764_right.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_28_gram798_run0 :=
  box12112_28_gram798_run0_eq

private def box12112_28_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram798_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram798_left : Option (Grid 12) := box12112_28_gram798_leftRows.map Grid.ofRows
private theorem box12112_28_gram798_left_eq : splitChild? row12112Orientation.signs box12112_28_gram798_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram798_left := by decide +kernel

private def box12112_28_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram798_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram798_right : Option (Grid 12) := box12112_28_gram798_rightRows.map Grid.ofRows
private theorem box12112_28_gram798_right_eq : splitChild? row12112Orientation.signs box12112_28_gram798_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram798_right := by decide +kernel

private def box12112_28_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram798_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_28_gram799_run0 : Option (Grid 12) := box12112_28_gram799_run0Rows.map Grid.ofRows
private theorem box12112_28_gram799_run0_eq : (box12112_28_gram798_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_28_gram799_run0 := by decide +kernel

private theorem box12112_28_gram799_run : box12112_28_gram798_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_28_gram799_run0 :=
  box12112_28_gram799_run0_eq

private def box12112_28_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram799_run0 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram799_left : Option (Grid 12) := box12112_28_gram799_leftRows.map Grid.ofRows
private theorem box12112_28_gram799_left_eq : splitChild? row12112Orientation.signs box12112_28_gram799_run0 0 0 2 3 (65499201282187) false = box12112_28_gram799_left := by decide +kernel

private def box12112_28_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram799_run0 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram799_right : Option (Grid 12) := box12112_28_gram799_rightRows.map Grid.ofRows
private theorem box12112_28_gram799_right_eq : splitChild? row12112Orientation.signs box12112_28_gram799_run0 0 0 2 3 (65499201282187) true = box12112_28_gram799_right := by decide +kernel

private def box12112_28_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram799_left.bind (run row12112Orientation.signs 11 0x72859271752172857521728371838152813251322130))).map Grid.toRows)
private def box12112_28_gram800_run0 : Option (Grid 12) := box12112_28_gram800_run0Rows.map Grid.ofRows
private theorem box12112_28_gram800_run0_eq : (box12112_28_gram799_left.bind (run row12112Orientation.signs 11 0x72859271752172857521728371838152813251322130)) = box12112_28_gram800_run0 := by decide +kernel

private theorem box12112_28_gram800_run : box12112_28_gram799_left.bind (run row12112Orientation.signs 11 0x72859271752172857521728371838152813251322130) = box12112_28_gram800_run0 :=
  box12112_28_gram800_run0_eq

private def box12112_28_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram800_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram800_left : Option (Grid 12) := box12112_28_gram800_leftRows.map Grid.ofRows
private theorem box12112_28_gram800_left_eq : splitChild? row12112Orientation.signs box12112_28_gram800_run0 0 0 3 6 (56241106166754) false = box12112_28_gram800_left := by decide +kernel

private def box12112_28_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram800_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram800_right : Option (Grid 12) := box12112_28_gram800_rightRows.map Grid.ofRows
private theorem box12112_28_gram800_right_eq : splitChild? row12112Orientation.signs box12112_28_gram800_run0 0 0 3 6 (56241106166754) true = box12112_28_gram800_right := by decide +kernel

private def box12112_28_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram800_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b372b263b372936243919271a251a19491838673b263936276326132))).map Grid.toRows)
private def box12112_28_gram801_run0 : Option (Grid 12) := box12112_28_gram801_run0Rows.map Grid.ofRows
private theorem box12112_28_gram801_run0_eq : (box12112_28_gram800_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b372b263b372936243919271a251a19491838673b263936276326132)) = box12112_28_gram801_run0 := by decide +kernel

private theorem box12112_28_gram801_run : box12112_28_gram800_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b372b263b372936243919271a251a19491838673b263936276326132) = box12112_28_gram801_run0 :=
  box12112_28_gram801_run0_eq

private def box12112_28_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram801_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram801_left : Option (Grid 12) := box12112_28_gram801_leftRows.map Grid.ofRows
private theorem box12112_28_gram801_left_eq : splitChild? row12112Orientation.signs box12112_28_gram801_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram801_left := by decide +kernel

private def box12112_28_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram801_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram801_right : Option (Grid 12) := box12112_28_gram801_rightRows.map Grid.ofRows
private theorem box12112_28_gram801_right_eq : splitChild? row12112Orientation.signs box12112_28_gram801_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram801_right := by decide +kernel

private def box12112_28_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram801_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram802_run0 : Option (Grid 12) := box12112_28_gram802_run0Rows.map Grid.ofRows
private theorem box12112_28_gram802_run0_eq : (box12112_28_gram801_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram802_run0 := by decide +kernel

private theorem box12112_28_gram802_run : box12112_28_gram801_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram802_run0 :=
  box12112_28_gram802_run0_eq

def box12112_28_gram802 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram802_checked : box12112_28_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram801_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram802_run (by decide +kernel)

private def box12112_28_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram801_right.bind (run row12112Orientation.signs 32 0x21636143214343b2b372b342b432643242b14251b421432154ba4296b1a4b263b372a152b432b13243916451425154baa2b7928691838673b563b263b372936276326532b432513243919271a7219286728591837183b26342535382b372815286328132))).map Grid.toRows)
private def box12112_28_gram803_run0 : Option (Grid 12) := box12112_28_gram803_run0Rows.map Grid.ofRows
private theorem box12112_28_gram803_run0_eq : (box12112_28_gram801_right.bind (run row12112Orientation.signs 32 0x21636143214343b2b372b342b432643242b14251b421432154ba4296b1a4b263b372a152b432b13243916451425154baa2b7928691838673b563b263b372936276326532b432513243919271a7219286728591837183b26342535382b372815286328132)) = box12112_28_gram803_run0 := by decide +kernel

private def box12112_28_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram803_run0.bind (run row12112Orientation.signs 18 0x21636143214343b2b372b342b432643242b14251b421432154ba4296b1a4b263b372a152))).map Grid.toRows)
private def box12112_28_gram803_run32 : Option (Grid 12) := box12112_28_gram803_run32Rows.map Grid.ofRows
private theorem box12112_28_gram803_run32_eq : (box12112_28_gram803_run0.bind (run row12112Orientation.signs 18 0x21636143214343b2b372b342b432643242b14251b421432154ba4296b1a4b263b372a152)) = box12112_28_gram803_run32 := by decide +kernel

private theorem box12112_28_gram803_run : box12112_28_gram801_right.bind (run row12112Orientation.signs 50 0x21636143214343b2b372b342b432643242b14251b421432154ba4296b1a4b263b372a152b432b13243916451425154baa2b7928691838673b563b263b372936276326532b432513243919271a7219286728591837183b26342535382b372815286328132) = box12112_28_gram803_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x21636143214343b2b372b342b432643242b14251b421432154ba4296b1a4b263b372a152b432b13243916451425154baa2b7928691838673b563b263b372936276326532b432513243919271a7219286728591837183b26342535382b372815286328132 box12112_28_gram803_run0_eq (box12112_28_gram803_run32_eq)

def box12112_28_gram803 : Tree 12 := .close 50 0x21636143214343b2b372b342b432643242b14251b421432154ba4296b1a4b263b372a152b432b13243916451425154baa2b7928691838673b563b263b372936276326532b432513243919271a7219286728591837183b26342535382b372815286328132
private theorem box12112_28_gram803_checked : box12112_28_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram801_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram803_run (by decide +kernel)

def box12112_28_gram801 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b372b263b372936243919271a251a19491838673b263936276326132 2 8 (-152780222060812) box12112_28_gram802 box12112_28_gram803
private theorem box12112_28_gram801_checked : box12112_28_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram800_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram801_run box12112_28_gram801_left_eq box12112_28_gram801_right_eq box12112_28_gram802_checked box12112_28_gram803_checked

private theorem box12112_28_gram804_run : box12112_28_gram800_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram800_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram800_right

private def box12112_28_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram800_right 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram804_left : Option (Grid 12) := box12112_28_gram804_leftRows.map Grid.ofRows
private theorem box12112_28_gram804_left_eq : splitChild? row12112Orientation.signs box12112_28_gram800_right 0 0 2 8 (-152780222060812) false = box12112_28_gram804_left := by decide +kernel

private def box12112_28_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram800_right 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram804_right : Option (Grid 12) := box12112_28_gram804_rightRows.map Grid.ofRows
private theorem box12112_28_gram804_right_eq : splitChild? row12112Orientation.signs box12112_28_gram800_right 0 0 2 8 (-152780222060812) true = box12112_28_gram804_right := by decide +kernel

private def box12112_28_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram804_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram805_run0 : Option (Grid 12) := box12112_28_gram805_run0Rows.map Grid.ofRows
private theorem box12112_28_gram805_run0_eq : (box12112_28_gram804_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram805_run0 := by decide +kernel

private theorem box12112_28_gram805_run : box12112_28_gram804_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram805_run0 :=
  box12112_28_gram805_run0_eq

def box12112_28_gram805 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram805_checked : box12112_28_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram804_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram805_run (by decide +kernel)

private def box12112_28_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram804_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263))).map Grid.toRows)
private def box12112_28_gram806_run0 : Option (Grid 12) := box12112_28_gram806_run0Rows.map Grid.ofRows
private theorem box12112_28_gram806_run0_eq : (box12112_28_gram804_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263)) = box12112_28_gram806_run0 := by decide +kernel

private theorem box12112_28_gram806_run : box12112_28_gram804_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263) = box12112_28_gram806_run0 :=
  box12112_28_gram806_run0_eq

private def box12112_28_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram806_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram806_left : Option (Grid 12) := box12112_28_gram806_leftRows.map Grid.ofRows
private theorem box12112_28_gram806_left_eq : splitChild? row12112Orientation.signs box12112_28_gram806_run0 0 0 2 3 (59379061444941) false = box12112_28_gram806_left := by decide +kernel

private def box12112_28_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram806_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram806_right : Option (Grid 12) := box12112_28_gram806_rightRows.map Grid.ofRows
private theorem box12112_28_gram806_right_eq : splitChild? row12112Orientation.signs box12112_28_gram806_run0 0 0 2 3 (59379061444941) true = box12112_28_gram806_right := by decide +kernel

private def box12112_28_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram806_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b372b17293626532b1328132713251322130))).map Grid.toRows)
private def box12112_28_gram807_run0 : Option (Grid 12) := box12112_28_gram807_run0Rows.map Grid.ofRows
private theorem box12112_28_gram807_run0_eq : (box12112_28_gram806_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b372b17293626532b1328132713251322130)) = box12112_28_gram807_run0 := by decide +kernel

private theorem box12112_28_gram807_run : box12112_28_gram806_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b372b17293626532b1328132713251322130) = box12112_28_gram807_run0 :=
  box12112_28_gram807_run0_eq

def box12112_28_gram807 : Tree 12 := .close 15 0x51bab1a5a1949183b5635382b372b17293626532b1328132713251322130
private theorem box12112_28_gram807_checked : box12112_28_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram806_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram807_run (by decide +kernel)

private def box12112_28_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram806_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram808_run0 : Option (Grid 12) := box12112_28_gram808_run0Rows.map Grid.ofRows
private theorem box12112_28_gram808_run0_eq : (box12112_28_gram806_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram808_run0 := by decide +kernel

private theorem box12112_28_gram808_run : box12112_28_gram806_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram808_run0 :=
  box12112_28_gram808_run0_eq

def box12112_28_gram808 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram808_checked : box12112_28_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram806_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram808_run (by decide +kernel)

def box12112_28_gram806 : Tree 12 := .split 6 0xb263b372b263b3727285b263 2 3 (59379061444941) box12112_28_gram807 box12112_28_gram808
private theorem box12112_28_gram806_checked : box12112_28_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram804_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram806_run box12112_28_gram806_left_eq box12112_28_gram806_right_eq box12112_28_gram807_checked box12112_28_gram808_checked

def box12112_28_gram804 : Tree 12 := .split 0 0x0 2 8 (-152780222060812) box12112_28_gram805 box12112_28_gram806
private theorem box12112_28_gram804_checked : box12112_28_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram800_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram804_run box12112_28_gram804_left_eq box12112_28_gram804_right_eq box12112_28_gram805_checked box12112_28_gram806_checked

def box12112_28_gram800 : Tree 12 := .split 11 0x72859271752172857521728371838152813251322130 3 6 (56241106166754) box12112_28_gram801 box12112_28_gram804
private theorem box12112_28_gram800_checked : box12112_28_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram799_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram800_run box12112_28_gram800_left_eq box12112_28_gram800_right_eq box12112_28_gram801_checked box12112_28_gram804_checked

private def box12112_28_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram799_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram809_run0 : Option (Grid 12) := box12112_28_gram809_run0Rows.map Grid.ofRows
private theorem box12112_28_gram809_run0_eq : (box12112_28_gram799_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram809_run0 := by decide +kernel

private theorem box12112_28_gram809_run : box12112_28_gram799_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram809_run0 :=
  box12112_28_gram809_run0_eq

def box12112_28_gram809 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram809_checked : box12112_28_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram799_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram809_run (by decide +kernel)

def box12112_28_gram799 : Tree 12 := .split 1 0xb162 2 3 (65499201282187) box12112_28_gram800 box12112_28_gram809
private theorem box12112_28_gram799_checked : box12112_28_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram798_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram799_run box12112_28_gram799_left_eq box12112_28_gram799_right_eq box12112_28_gram800_checked box12112_28_gram809_checked

private theorem box12112_28_gram810_run : box12112_28_gram798_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram798_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram798_right

private def box12112_28_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram798_right 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram810_left : Option (Grid 12) := box12112_28_gram810_leftRows.map Grid.ofRows
private theorem box12112_28_gram810_left_eq : splitChild? row12112Orientation.signs box12112_28_gram798_right 0 0 2 3 (65499201282187) false = box12112_28_gram810_left := by decide +kernel

private def box12112_28_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram798_right 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram810_right : Option (Grid 12) := box12112_28_gram810_rightRows.map Grid.ofRows
private theorem box12112_28_gram810_right_eq : splitChild? row12112Orientation.signs box12112_28_gram798_right 0 0 2 3 (65499201282187) true = box12112_28_gram810_right := by decide +kernel

private def box12112_28_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram810_left.bind (run row12112Orientation.signs 3 0xb16251322130))).map Grid.toRows)
private def box12112_28_gram811_run0 : Option (Grid 12) := box12112_28_gram811_run0Rows.map Grid.ofRows
private theorem box12112_28_gram811_run0_eq : (box12112_28_gram810_left.bind (run row12112Orientation.signs 3 0xb16251322130)) = box12112_28_gram811_run0 := by decide +kernel

private theorem box12112_28_gram811_run : box12112_28_gram810_left.bind (run row12112Orientation.signs 3 0xb16251322130) = box12112_28_gram811_run0 :=
  box12112_28_gram811_run0_eq

private def box12112_28_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram811_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram811_left : Option (Grid 12) := box12112_28_gram811_leftRows.map Grid.ofRows
private theorem box12112_28_gram811_left_eq : splitChild? row12112Orientation.signs box12112_28_gram811_run0 0 0 3 6 (56241106166754) false = box12112_28_gram811_left := by decide +kernel

private def box12112_28_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram811_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram811_right : Option (Grid 12) := box12112_28_gram811_rightRows.map Grid.ofRows
private theorem box12112_28_gram811_right_eq : splitChild? row12112Orientation.signs box12112_28_gram811_run0 0 0 3 6 (56241106166754) true = box12112_28_gram811_right := by decide +kernel

private def box12112_28_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram811_left.bind (run row12112Orientation.signs 4 0x7285756376836532))).map Grid.toRows)
private def box12112_28_gram812_run0 : Option (Grid 12) := box12112_28_gram812_run0Rows.map Grid.ofRows
private theorem box12112_28_gram812_run0_eq : (box12112_28_gram811_left.bind (run row12112Orientation.signs 4 0x7285756376836532)) = box12112_28_gram812_run0 := by decide +kernel

private theorem box12112_28_gram812_run : box12112_28_gram811_left.bind (run row12112Orientation.signs 4 0x7285756376836532) = box12112_28_gram812_run0 :=
  box12112_28_gram812_run0_eq

private def box12112_28_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram812_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram812_left : Option (Grid 12) := box12112_28_gram812_leftRows.map Grid.ofRows
private theorem box12112_28_gram812_left_eq : splitChild? row12112Orientation.signs box12112_28_gram812_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram812_left := by decide +kernel

private def box12112_28_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram812_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram812_right : Option (Grid 12) := box12112_28_gram812_rightRows.map Grid.ofRows
private theorem box12112_28_gram812_right_eq : splitChild? row12112Orientation.signs box12112_28_gram812_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram812_right := by decide +kernel

private def box12112_28_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram812_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b37272859183b263b372936292717521728572837183b26381528132))).map Grid.toRows)
private def box12112_28_gram813_run0 : Option (Grid 12) := box12112_28_gram813_run0Rows.map Grid.ofRows
private theorem box12112_28_gram813_run0_eq : (box12112_28_gram812_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b37272859183b263b372936292717521728572837183b26381528132)) = box12112_28_gram813_run0 := by decide +kernel

private theorem box12112_28_gram813_run : box12112_28_gram812_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b37272859183b263b372936292717521728572837183b26381528132) = box12112_28_gram813_run0 :=
  box12112_28_gram813_run0_eq

private def box12112_28_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram813_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram813_left : Option (Grid 12) := box12112_28_gram813_leftRows.map Grid.ofRows
private theorem box12112_28_gram813_left_eq : splitChild? row12112Orientation.signs box12112_28_gram813_run0 0 0 2 3 (59379061444941) false = box12112_28_gram813_left := by decide +kernel

private def box12112_28_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram813_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram813_right : Option (Grid 12) := box12112_28_gram813_rightRows.map Grid.ofRows
private theorem box12112_28_gram813_right_eq : splitChild? row12112Orientation.signs box12112_28_gram813_run0 0 0 2 3 (59379061444941) true = box12112_28_gram813_right := by decide +kernel

private def box12112_28_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram813_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b37291626532b132613251322130))).map Grid.toRows)
private def box12112_28_gram814_run0 : Option (Grid 12) := box12112_28_gram814_run0Rows.map Grid.ofRows
private theorem box12112_28_gram814_run0_eq : (box12112_28_gram813_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b37291626532b132613251322130)) = box12112_28_gram814_run0 := by decide +kernel

private theorem box12112_28_gram814_run : box12112_28_gram813_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b37291626532b132613251322130) = box12112_28_gram814_run0 :=
  box12112_28_gram814_run0_eq

def box12112_28_gram814 : Tree 12 := .close 24 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b37291626532b132613251322130
private theorem box12112_28_gram814_checked : box12112_28_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram813_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram814_run (by decide +kernel)

private def box12112_28_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram813_right.bind (run row12112Orientation.signs 28 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram815_run0 : Option (Grid 12) := box12112_28_gram815_run0Rows.map Grid.ofRows
private theorem box12112_28_gram815_run0_eq : (box12112_28_gram813_right.bind (run row12112Orientation.signs 28 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b37293626532b1328132513292712130)) = box12112_28_gram815_run0 := by decide +kernel

private theorem box12112_28_gram815_run : box12112_28_gram813_right.bind (run row12112Orientation.signs 28 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b37293626532b1328132513292712130) = box12112_28_gram815_run0 :=
  box12112_28_gram815_run0_eq

def box12112_28_gram815 : Tree 12 := .close 28 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b37293626532b1328132513292712130
private theorem box12112_28_gram815_checked : box12112_28_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram813_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram815_run (by decide +kernel)

def box12112_28_gram813 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b37272859183b263b372936292717521728572837183b26381528132 2 3 (59379061444941) box12112_28_gram814 box12112_28_gram815
private theorem box12112_28_gram813_checked : box12112_28_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram812_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram813_run box12112_28_gram813_left_eq box12112_28_gram813_right_eq box12112_28_gram814_checked box12112_28_gram815_checked

private def box12112_28_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram812_right.bind (run row12112Orientation.signs 13 0xb263b3729286b2638163b37286328673b263b37276327283b263))).map Grid.toRows)
private def box12112_28_gram816_run0 : Option (Grid 12) := box12112_28_gram816_run0Rows.map Grid.ofRows
private theorem box12112_28_gram816_run0_eq : (box12112_28_gram812_right.bind (run row12112Orientation.signs 13 0xb263b3729286b2638163b37286328673b263b37276327283b263)) = box12112_28_gram816_run0 := by decide +kernel

private theorem box12112_28_gram816_run : box12112_28_gram812_right.bind (run row12112Orientation.signs 13 0xb263b3729286b2638163b37286328673b263b37276327283b263) = box12112_28_gram816_run0 :=
  box12112_28_gram816_run0_eq

private def box12112_28_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram816_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram816_left : Option (Grid 12) := box12112_28_gram816_leftRows.map Grid.ofRows
private theorem box12112_28_gram816_left_eq : splitChild? row12112Orientation.signs box12112_28_gram816_run0 0 0 2 3 (59379061444941) false = box12112_28_gram816_left := by decide +kernel

private def box12112_28_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram816_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram816_right : Option (Grid 12) := box12112_28_gram816_rightRows.map Grid.ofRows
private theorem box12112_28_gram816_right_eq : splitChild? row12112Orientation.signs box12112_28_gram816_run0 0 0 2 3 (59379061444941) true = box12112_28_gram816_right := by decide +kernel

private def box12112_28_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram816_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56351829162b132813261322130))).map Grid.toRows)
private def box12112_28_gram817_run0 : Option (Grid 12) := box12112_28_gram817_run0Rows.map Grid.ofRows
private theorem box12112_28_gram817_run0_eq : (box12112_28_gram816_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56351829162b132813261322130)) = box12112_28_gram817_run0 := by decide +kernel

private theorem box12112_28_gram817_run : box12112_28_gram816_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56351829162b132813261322130) = box12112_28_gram817_run0 :=
  box12112_28_gram817_run0_eq

def box12112_28_gram817 : Tree 12 := .close 9 0xb1a5a194b56351829162b132813261322130
private theorem box12112_28_gram817_checked : box12112_28_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram816_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram817_run (by decide +kernel)

private def box12112_28_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram816_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram818_run0 : Option (Grid 12) := box12112_28_gram818_run0Rows.map Grid.ofRows
private theorem box12112_28_gram818_run0_eq : (box12112_28_gram816_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130)) = box12112_28_gram818_run0 := by decide +kernel

private theorem box12112_28_gram818_run : box12112_28_gram816_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130) = box12112_28_gram818_run0 :=
  box12112_28_gram818_run0_eq

def box12112_28_gram818 : Tree 12 := .close 12 0xb1a5a194b5635382518291626532b1328132613251322130
private theorem box12112_28_gram818_checked : box12112_28_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram816_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram818_run (by decide +kernel)

def box12112_28_gram816 : Tree 12 := .split 13 0xb263b3729286b2638163b37286328673b263b37276327283b263 2 3 (59379061444941) box12112_28_gram817 box12112_28_gram818
private theorem box12112_28_gram816_checked : box12112_28_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram812_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram816_run box12112_28_gram816_left_eq box12112_28_gram816_right_eq box12112_28_gram817_checked box12112_28_gram818_checked

def box12112_28_gram812 : Tree 12 := .split 4 0x7285756376836532 2 8 (-130234429369521) box12112_28_gram813 box12112_28_gram816
private theorem box12112_28_gram812_checked : box12112_28_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram811_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram812_run box12112_28_gram812_left_eq box12112_28_gram812_right_eq box12112_28_gram813_checked box12112_28_gram816_checked

private def box12112_28_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram811_right.bind (run row12112Orientation.signs 4 0x7285756376836132))).map Grid.toRows)
private def box12112_28_gram819_run0 : Option (Grid 12) := box12112_28_gram819_run0Rows.map Grid.ofRows
private theorem box12112_28_gram819_run0_eq : (box12112_28_gram811_right.bind (run row12112Orientation.signs 4 0x7285756376836132)) = box12112_28_gram819_run0 := by decide +kernel

private theorem box12112_28_gram819_run : box12112_28_gram811_right.bind (run row12112Orientation.signs 4 0x7285756376836132) = box12112_28_gram819_run0 :=
  box12112_28_gram819_run0_eq

private def box12112_28_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram819_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram819_left : Option (Grid 12) := box12112_28_gram819_leftRows.map Grid.ofRows
private theorem box12112_28_gram819_left_eq : splitChild? row12112Orientation.signs box12112_28_gram819_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram819_left := by decide +kernel

private def box12112_28_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram819_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram819_right : Option (Grid 12) := box12112_28_gram819_rightRows.map Grid.ofRows
private theorem box12112_28_gram819_right_eq : splitChild? row12112Orientation.signs box12112_28_gram819_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram819_right := by decide +kernel

private def box12112_28_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram819_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37272857521728572837183b26381528132))).map Grid.toRows)
private def box12112_28_gram820_run0 : Option (Grid 12) := box12112_28_gram820_run0Rows.map Grid.ofRows
private theorem box12112_28_gram820_run0_eq : (box12112_28_gram819_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37272857521728572837183b26381528132)) = box12112_28_gram820_run0 := by decide +kernel

private theorem box12112_28_gram820_run : box12112_28_gram819_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37272857521728572837183b26381528132) = box12112_28_gram820_run0 :=
  box12112_28_gram820_run0_eq

private def box12112_28_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram820_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram820_left : Option (Grid 12) := box12112_28_gram820_leftRows.map Grid.ofRows
private theorem box12112_28_gram820_left_eq : splitChild? row12112Orientation.signs box12112_28_gram820_run0 0 0 2 3 (59379061444941) false = box12112_28_gram820_left := by decide +kernel

private def box12112_28_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram820_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram820_right : Option (Grid 12) := box12112_28_gram820_rightRows.map Grid.ofRows
private theorem box12112_28_gram820_right_eq : splitChild? row12112Orientation.signs box12112_28_gram820_run0 0 0 2 3 (59379061444941) true = box12112_28_gram820_right := by decide +kernel

private def box12112_28_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram820_left.bind (run row12112Orientation.signs 13 0x51baa152a2b1b1a5a194b56391626532b1326132513292712130))).map Grid.toRows)
private def box12112_28_gram821_run0 : Option (Grid 12) := box12112_28_gram821_run0Rows.map Grid.ofRows
private theorem box12112_28_gram821_run0_eq : (box12112_28_gram820_left.bind (run row12112Orientation.signs 13 0x51baa152a2b1b1a5a194b56391626532b1326132513292712130)) = box12112_28_gram821_run0 := by decide +kernel

private theorem box12112_28_gram821_run : box12112_28_gram820_left.bind (run row12112Orientation.signs 13 0x51baa152a2b1b1a5a194b56391626532b1326132513292712130) = box12112_28_gram821_run0 :=
  box12112_28_gram821_run0_eq

def box12112_28_gram821 : Tree 12 := .close 13 0x51baa152a2b1b1a5a194b56391626532b1326132513292712130
private theorem box12112_28_gram821_checked : box12112_28_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram820_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram821_run (by decide +kernel)

private def box12112_28_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram820_right.bind (run row12112Orientation.signs 32 0x543254b142b154614251b521b421532154ba51ba42a5b563b263b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130))).map Grid.toRows)
private def box12112_28_gram822_run0 : Option (Grid 12) := box12112_28_gram822_run0Rows.map Grid.ofRows
private theorem box12112_28_gram822_run0_eq : (box12112_28_gram820_right.bind (run row12112Orientation.signs 32 0x543254b142b154614251b521b421532154ba51ba42a5b563b263b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130)) = box12112_28_gram822_run0 := by decide +kernel

private def box12112_28_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram822_run0.bind (run row12112Orientation.signs 4 0x543254b142b15461))).map Grid.toRows)
private def box12112_28_gram822_run32 : Option (Grid 12) := box12112_28_gram822_run32Rows.map Grid.ofRows
private theorem box12112_28_gram822_run32_eq : (box12112_28_gram822_run0.bind (run row12112Orientation.signs 4 0x543254b142b15461)) = box12112_28_gram822_run32 := by decide +kernel

private theorem box12112_28_gram822_run : box12112_28_gram820_right.bind (run row12112Orientation.signs 36 0x543254b142b154614251b521b421532154ba51ba42a5b563b263b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130) = box12112_28_gram822_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x543254b142b154614251b521b421532154ba51ba42a5b563b263b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130 box12112_28_gram822_run0_eq (box12112_28_gram822_run32_eq)

def box12112_28_gram822 : Tree 12 := .close 36 0x543254b142b154614251b521b421532154ba51ba42a5b563b263b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130
private theorem box12112_28_gram822_checked : box12112_28_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram820_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram822_run (by decide +kernel)

def box12112_28_gram820 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b37272857521728572837183b26381528132 2 3 (59379061444941) box12112_28_gram821 box12112_28_gram822
private theorem box12112_28_gram820_checked : box12112_28_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram819_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram820_run box12112_28_gram820_left_eq box12112_28_gram820_right_eq box12112_28_gram821_checked box12112_28_gram822_checked

private def box12112_28_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram819_right.bind (run row12112Orientation.signs 30 0x42b3426343214310429664814031846543b2b372813264514251549695869286b2638163b37286328673b263b37276326532513242857283b2635382))).map Grid.toRows)
private def box12112_28_gram823_run0 : Option (Grid 12) := box12112_28_gram823_run0Rows.map Grid.ofRows
private theorem box12112_28_gram823_run0_eq : (box12112_28_gram819_right.bind (run row12112Orientation.signs 30 0x42b3426343214310429664814031846543b2b372813264514251549695869286b2638163b37286328673b263b37276326532513242857283b2635382)) = box12112_28_gram823_run0 := by decide +kernel

private theorem box12112_28_gram823_run : box12112_28_gram819_right.bind (run row12112Orientation.signs 30 0x42b3426343214310429664814031846543b2b372813264514251549695869286b2638163b37286328673b263b37276326532513242857283b2635382) = box12112_28_gram823_run0 :=
  box12112_28_gram823_run0_eq

def box12112_28_gram823 : Tree 12 := .close 30 0x42b3426343214310429664814031846543b2b372813264514251549695869286b2638163b37286328673b263b37276326532513242857283b2635382
private theorem box12112_28_gram823_checked : box12112_28_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram819_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram823_run (by decide +kernel)

def box12112_28_gram819 : Tree 12 := .split 4 0x7285756376836132 2 8 (-130234429369521) box12112_28_gram820 box12112_28_gram823
private theorem box12112_28_gram819_checked : box12112_28_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram811_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram819_run box12112_28_gram819_left_eq box12112_28_gram819_right_eq box12112_28_gram820_checked box12112_28_gram823_checked

def box12112_28_gram811 : Tree 12 := .split 3 0xb16251322130 3 6 (56241106166754) box12112_28_gram812 box12112_28_gram819
private theorem box12112_28_gram811_checked : box12112_28_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram810_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram811_run box12112_28_gram811_left_eq box12112_28_gram811_right_eq box12112_28_gram812_checked box12112_28_gram819_checked

private def box12112_28_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram810_right.bind (run row12112Orientation.signs 14 0x927175217285752172857521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_28_gram824_run0 : Option (Grid 12) := box12112_28_gram824_run0Rows.map Grid.ofRows
private theorem box12112_28_gram824_run0_eq : (box12112_28_gram810_right.bind (run row12112Orientation.signs 14 0x927175217285752172857521728371834253b1628152813251322130)) = box12112_28_gram824_run0 := by decide +kernel

private theorem box12112_28_gram824_run : box12112_28_gram810_right.bind (run row12112Orientation.signs 14 0x927175217285752172857521728371834253b1628152813251322130) = box12112_28_gram824_run0 :=
  box12112_28_gram824_run0_eq

private def box12112_28_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram824_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram824_left : Option (Grid 12) := box12112_28_gram824_leftRows.map Grid.ofRows
private theorem box12112_28_gram824_left_eq : splitChild? row12112Orientation.signs box12112_28_gram824_run0 0 0 3 6 (56241106166754) false = box12112_28_gram824_left := by decide +kernel

private def box12112_28_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram824_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram824_right : Option (Grid 12) := box12112_28_gram824_rightRows.map Grid.ofRows
private theorem box12112_28_gram824_right_eq : splitChild? row12112Orientation.signs box12112_28_gram824_run0 0 0 3 6 (56241106166754) true = box12112_28_gram824_right := by decide +kernel

private def box12112_28_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram824_left.bind (run row12112Orientation.signs 10 0xb263b3729362b263b3728673b263763261326032))).map Grid.toRows)
private def box12112_28_gram825_run0 : Option (Grid 12) := box12112_28_gram825_run0Rows.map Grid.ofRows
private theorem box12112_28_gram825_run0_eq : (box12112_28_gram824_left.bind (run row12112Orientation.signs 10 0xb263b3729362b263b3728673b263763261326032)) = box12112_28_gram825_run0 := by decide +kernel

private theorem box12112_28_gram825_run : box12112_28_gram824_left.bind (run row12112Orientation.signs 10 0xb263b3729362b263b3728673b263763261326032) = box12112_28_gram825_run0 :=
  box12112_28_gram825_run0_eq

private def box12112_28_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram825_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram825_left : Option (Grid 12) := box12112_28_gram825_leftRows.map Grid.ofRows
private theorem box12112_28_gram825_left_eq : splitChild? row12112Orientation.signs box12112_28_gram825_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram825_left := by decide +kernel

private def box12112_28_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram825_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram825_right : Option (Grid 12) := box12112_28_gram825_rightRows.map Grid.ofRows
private theorem box12112_28_gram825_right_eq : splitChild? row12112Orientation.signs box12112_28_gram825_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram825_right := by decide +kernel

private def box12112_28_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram825_left.bind (run row12112Orientation.signs 32 0x61949174645374b2b43242517421432174ba54ba4296b563b263b372b4324321643042107483b263b372439140319286849391838673b263b3729362763243919271a7219286a2857285a194728391837183b26342535382b372815286328132))).map Grid.toRows)
private def box12112_28_gram826_run0 : Option (Grid 12) := box12112_28_gram826_run0Rows.map Grid.ofRows
private theorem box12112_28_gram826_run0_eq : (box12112_28_gram825_left.bind (run row12112Orientation.signs 32 0x61949174645374b2b43242517421432174ba54ba4296b563b263b372b4324321643042107483b263b372439140319286849391838673b263b3729362763243919271a7219286a2857285a194728391837183b26342535382b372815286328132)) = box12112_28_gram826_run0 := by decide +kernel

private def box12112_28_gram826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram826_run0.bind (run row12112Orientation.signs 16 0x61949174645374b2b43242517421432174ba54ba4296b563b263b372b4324321))).map Grid.toRows)
private def box12112_28_gram826_run32 : Option (Grid 12) := box12112_28_gram826_run32Rows.map Grid.ofRows
private theorem box12112_28_gram826_run32_eq : (box12112_28_gram826_run0.bind (run row12112Orientation.signs 16 0x61949174645374b2b43242517421432174ba54ba4296b563b263b372b4324321)) = box12112_28_gram826_run32 := by decide +kernel

private theorem box12112_28_gram826_run : box12112_28_gram825_left.bind (run row12112Orientation.signs 48 0x61949174645374b2b43242517421432174ba54ba4296b563b263b372b4324321643042107483b263b372439140319286849391838673b263b3729362763243919271a7219286a2857285a194728391837183b26342535382b372815286328132) = box12112_28_gram826_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x61949174645374b2b43242517421432174ba54ba4296b563b263b372b4324321643042107483b263b372439140319286849391838673b263b3729362763243919271a7219286a2857285a194728391837183b26342535382b372815286328132 box12112_28_gram826_run0_eq (box12112_28_gram826_run32_eq)

def box12112_28_gram826 : Tree 12 := .close 48 0x61949174645374b2b43242517421432174ba54ba4296b563b263b372b4324321643042107483b263b372439140319286849391838673b263b3729362763243919271a7219286a2857285a194728391837183b26342535382b372815286328132
private theorem box12112_28_gram826_checked : box12112_28_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram825_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram826_run (by decide +kernel)

private def box12112_28_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram825_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b2634031b37243919183b263b3729362927172859183718381528132))).map Grid.toRows)
private def box12112_28_gram827_run0 : Option (Grid 12) := box12112_28_gram827_run0Rows.map Grid.ofRows
private theorem box12112_28_gram827_run0_eq : (box12112_28_gram825_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b2634031b37243919183b263b3729362927172859183718381528132)) = box12112_28_gram827_run0 := by decide +kernel

private theorem box12112_28_gram827_run : box12112_28_gram825_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b2634031b37243919183b263b3729362927172859183718381528132) = box12112_28_gram827_run0 :=
  box12112_28_gram827_run0_eq

private def box12112_28_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram827_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram827_left : Option (Grid 12) := box12112_28_gram827_leftRows.map Grid.ofRows
private theorem box12112_28_gram827_left_eq : splitChild? row12112Orientation.signs box12112_28_gram827_run0 0 0 2 3 (71619341119433) false = box12112_28_gram827_left := by decide +kernel

private def box12112_28_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram827_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram827_right : Option (Grid 12) := box12112_28_gram827_rightRows.map Grid.ofRows
private theorem box12112_28_gram827_right_eq : splitChild? row12112Orientation.signs box12112_28_gram827_run0 0 0 2 3 (71619341119433) true = box12112_28_gram827_right := by decide +kernel

private def box12112_28_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram827_left.bind (run row12112Orientation.signs 27 0x326442b34263b372436164514351425154bab563b263b372b4324321b2634253b3724391546142107283918393626532613251322130))).map Grid.toRows)
private def box12112_28_gram828_run0 : Option (Grid 12) := box12112_28_gram828_run0Rows.map Grid.ofRows
private theorem box12112_28_gram828_run0_eq : (box12112_28_gram827_left.bind (run row12112Orientation.signs 27 0x326442b34263b372436164514351425154bab563b263b372b4324321b2634253b3724391546142107283918393626532613251322130)) = box12112_28_gram828_run0 := by decide +kernel

private theorem box12112_28_gram828_run : box12112_28_gram827_left.bind (run row12112Orientation.signs 27 0x326442b34263b372436164514351425154bab563b263b372b4324321b2634253b3724391546142107283918393626532613251322130) = box12112_28_gram828_run0 :=
  box12112_28_gram828_run0_eq

def box12112_28_gram828 : Tree 12 := .close 27 0x326442b34263b372436164514351425154bab563b263b372b4324321b2634253b3724391546142107283918393626532613251322130
private theorem box12112_28_gram828_checked : box12112_28_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram827_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram828_run (by decide +kernel)

private def box12112_28_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram827_right.bind (run row12112Orientation.signs 32 0x326464b342b3b463b263426343b2b372b342b432643242b1436164514251b421432154ba42966194b563b263b372b43264514251432154bab563b263b372b172b43243914210728391837183b2634253b37293628152653281326132513292712130))).map Grid.toRows)
private def box12112_28_gram829_run0 : Option (Grid 12) := box12112_28_gram829_run0Rows.map Grid.ofRows
private theorem box12112_28_gram829_run0_eq : (box12112_28_gram827_right.bind (run row12112Orientation.signs 32 0x326464b342b3b463b263426343b2b372b342b432643242b1436164514251b421432154ba42966194b563b263b372b43264514251432154bab563b263b372b172b43243914210728391837183b2634253b37293628152653281326132513292712130)) = box12112_28_gram829_run0 := by decide +kernel

private def box12112_28_gram829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram829_run0.bind (run row12112Orientation.signs 17 0x326464b342b3b463b263426343b2b372b342b432643242b1436164514251b4214321))).map Grid.toRows)
private def box12112_28_gram829_run32 : Option (Grid 12) := box12112_28_gram829_run32Rows.map Grid.ofRows
private theorem box12112_28_gram829_run32_eq : (box12112_28_gram829_run0.bind (run row12112Orientation.signs 17 0x326464b342b3b463b263426343b2b372b342b432643242b1436164514251b4214321)) = box12112_28_gram829_run32 := by decide +kernel

private theorem box12112_28_gram829_run : box12112_28_gram827_right.bind (run row12112Orientation.signs 49 0x326464b342b3b463b263426343b2b372b342b432643242b1436164514251b421432154ba42966194b563b263b372b43264514251432154bab563b263b372b172b43243914210728391837183b2634253b37293628152653281326132513292712130) = box12112_28_gram829_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x326464b342b3b463b263426343b2b372b342b432643242b1436164514251b421432154ba42966194b563b263b372b43264514251432154bab563b263b372b172b43243914210728391837183b2634253b37293628152653281326132513292712130 box12112_28_gram829_run0_eq (box12112_28_gram829_run32_eq)

def box12112_28_gram829 : Tree 12 := .close 49 0x326464b342b3b463b263426343b2b372b342b432643242b1436164514251b421432154ba42966194b563b263b372b43264514251432154bab563b263b372b172b43243914210728391837183b2634253b37293628152653281326132513292712130
private theorem box12112_28_gram829_checked : box12112_28_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram827_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram829_run (by decide +kernel)

def box12112_28_gram827 : Tree 12 := .split 20 0xb263b372b263b372b263b372b2634031b37243919183b263b3729362927172859183718381528132 2 3 (71619341119433) box12112_28_gram828 box12112_28_gram829
private theorem box12112_28_gram827_checked : box12112_28_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram825_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram827_run box12112_28_gram827_left_eq box12112_28_gram827_right_eq box12112_28_gram828_checked box12112_28_gram829_checked

def box12112_28_gram825 : Tree 12 := .split 10 0xb263b3729362b263b3728673b263763261326032 2 8 (-130234429369521) box12112_28_gram826 box12112_28_gram827
private theorem box12112_28_gram825_checked : box12112_28_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram824_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram825_run box12112_28_gram825_left_eq box12112_28_gram825_right_eq box12112_28_gram826_checked box12112_28_gram827_checked

private def box12112_28_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram824_right.bind (run row12112Orientation.signs 8 0xb263b37293629271b263916265326132))).map Grid.toRows)
private def box12112_28_gram830_run0 : Option (Grid 12) := box12112_28_gram830_run0Rows.map Grid.ofRows
private theorem box12112_28_gram830_run0_eq : (box12112_28_gram824_right.bind (run row12112Orientation.signs 8 0xb263b37293629271b263916265326132)) = box12112_28_gram830_run0 := by decide +kernel

private theorem box12112_28_gram830_run : box12112_28_gram824_right.bind (run row12112Orientation.signs 8 0xb263b37293629271b263916265326132) = box12112_28_gram830_run0 :=
  box12112_28_gram830_run0_eq

private def box12112_28_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram830_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram830_left : Option (Grid 12) := box12112_28_gram830_leftRows.map Grid.ofRows
private theorem box12112_28_gram830_left_eq : splitChild? row12112Orientation.signs box12112_28_gram830_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram830_left := by decide +kernel

private def box12112_28_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram830_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram830_right : Option (Grid 12) := box12112_28_gram830_rightRows.map Grid.ofRows
private theorem box12112_28_gram830_right_eq : splitChild? row12112Orientation.signs box12112_28_gram830_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram830_right := by decide +kernel

private def box12112_28_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram830_left.bind (run row12112Orientation.signs 32 0xb172b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43243214210b263b37243914031b263b3729362439192717285728391837183b26342535382b37281528132))).map Grid.toRows)
private def box12112_28_gram831_run0 : Option (Grid 12) := box12112_28_gram831_run0Rows.map Grid.ofRows
private theorem box12112_28_gram831_run0_eq : (box12112_28_gram830_left.bind (run row12112Orientation.signs 32 0xb172b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43243214210b263b37243914031b263b3729362439192717285728391837183b26342535382b37281528132)) = box12112_28_gram831_run0 := by decide +kernel

private def box12112_28_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram831_run0.bind (run row12112Orientation.signs 6 0xb172b14242b14251b241b421))).map Grid.toRows)
private def box12112_28_gram831_run32 : Option (Grid 12) := box12112_28_gram831_run32Rows.map Grid.ofRows
private theorem box12112_28_gram831_run32_eq : (box12112_28_gram831_run0.bind (run row12112Orientation.signs 6 0xb172b14242b14251b241b421)) = box12112_28_gram831_run32 := by decide +kernel

private theorem box12112_28_gram831_run : box12112_28_gram830_left.bind (run row12112Orientation.signs 38 0xb172b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43243214210b263b37243914031b263b3729362439192717285728391837183b26342535382b37281528132) = box12112_28_gram831_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb172b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43243214210b263b37243914031b263b3729362439192717285728391837183b26342535382b37281528132 box12112_28_gram831_run0_eq (box12112_28_gram831_run32_eq)

def box12112_28_gram831 : Tree 12 := .close 38 0xb172b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43243214210b263b37243914031b263b3729362439192717285728391837183b26342535382b37281528132
private theorem box12112_28_gram831_checked : box12112_28_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram830_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram831_run (by decide +kernel)

private def box12112_28_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram830_right.bind (run row12112Orientation.signs 9 0xb263b3724031b263b3724391b263b3727285))).map Grid.toRows)
private def box12112_28_gram832_run0 : Option (Grid 12) := box12112_28_gram832_run0Rows.map Grid.ofRows
private theorem box12112_28_gram832_run0_eq : (box12112_28_gram830_right.bind (run row12112Orientation.signs 9 0xb263b3724031b263b3724391b263b3727285)) = box12112_28_gram832_run0 := by decide +kernel

private theorem box12112_28_gram832_run : box12112_28_gram830_right.bind (run row12112Orientation.signs 9 0xb263b3724031b263b3724391b263b3727285) = box12112_28_gram832_run0 :=
  box12112_28_gram832_run0_eq

private def box12112_28_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram832_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram832_left : Option (Grid 12) := box12112_28_gram832_leftRows.map Grid.ofRows
private theorem box12112_28_gram832_left_eq : splitChild? row12112Orientation.signs box12112_28_gram832_run0 0 0 2 3 (71619341119433) false = box12112_28_gram832_left := by decide +kernel

private def box12112_28_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram832_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram832_right : Option (Grid 12) := box12112_28_gram832_rightRows.map Grid.ofRows
private theorem box12112_28_gram832_right_eq : splitChild? row12112Orientation.signs box12112_28_gram832_run0 0 0 2 3 (71619341119433) true = box12112_28_gram832_right := by decide +kernel

private def box12112_28_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram832_left.bind (run row12112Orientation.signs 32 0x42b3b463426343b2b372b342b4324361645142514321421054ba4296b432645142514031432154bab563b2634253b372b4324391546142107283b263b3729362916265326132513292712130))).map Grid.toRows)
private def box12112_28_gram833_run0 : Option (Grid 12) := box12112_28_gram833_run0Rows.map Grid.ofRows
private theorem box12112_28_gram833_run0_eq : (box12112_28_gram832_left.bind (run row12112Orientation.signs 32 0x42b3b463426343b2b372b342b4324361645142514321421054ba4296b432645142514031432154bab563b2634253b372b4324391546142107283b263b3729362916265326132513292712130)) = box12112_28_gram833_run0 := by decide +kernel

private def box12112_28_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram833_run0.bind (run row12112Orientation.signs 6 0x42b3b463426343b2b372b342))).map Grid.toRows)
private def box12112_28_gram833_run32 : Option (Grid 12) := box12112_28_gram833_run32Rows.map Grid.ofRows
private theorem box12112_28_gram833_run32_eq : (box12112_28_gram833_run0.bind (run row12112Orientation.signs 6 0x42b3b463426343b2b372b342)) = box12112_28_gram833_run32 := by decide +kernel

private theorem box12112_28_gram833_run : box12112_28_gram832_left.bind (run row12112Orientation.signs 38 0x42b3b463426343b2b372b342b4324361645142514321421054ba4296b432645142514031432154bab563b2634253b372b4324391546142107283b263b3729362916265326132513292712130) = box12112_28_gram833_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x42b3b463426343b2b372b342b4324361645142514321421054ba4296b432645142514031432154bab563b2634253b372b4324391546142107283b263b3729362916265326132513292712130 box12112_28_gram833_run0_eq (box12112_28_gram833_run32_eq)

def box12112_28_gram833 : Tree 12 := .close 38 0x42b3b463426343b2b372b342b4324361645142514321421054ba4296b432645142514031432154bab563b2634253b372b4324391546142107283b263b3729362916265326132513292712130
private theorem box12112_28_gram833_checked : box12112_28_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram832_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram833_run (by decide +kernel)

private def box12112_28_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram832_right.bind (run row12112Orientation.signs 24 0xb241b4214296b26364304210b372b172b432403143214391421072837183b2634253b372916281528132513260322130))).map Grid.toRows)
private def box12112_28_gram834_run0 : Option (Grid 12) := box12112_28_gram834_run0Rows.map Grid.ofRows
private theorem box12112_28_gram834_run0_eq : (box12112_28_gram832_right.bind (run row12112Orientation.signs 24 0xb241b4214296b26364304210b372b172b432403143214391421072837183b2634253b372916281528132513260322130)) = box12112_28_gram834_run0 := by decide +kernel

private theorem box12112_28_gram834_run : box12112_28_gram832_right.bind (run row12112Orientation.signs 24 0xb241b4214296b26364304210b372b172b432403143214391421072837183b2634253b372916281528132513260322130) = box12112_28_gram834_run0 :=
  box12112_28_gram834_run0_eq

def box12112_28_gram834 : Tree 12 := .close 24 0xb241b4214296b26364304210b372b172b432403143214391421072837183b2634253b372916281528132513260322130
private theorem box12112_28_gram834_checked : box12112_28_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram832_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram834_run (by decide +kernel)

def box12112_28_gram832 : Tree 12 := .split 9 0xb263b3724031b263b3724391b263b3727285 2 3 (71619341119433) box12112_28_gram833 box12112_28_gram834
private theorem box12112_28_gram832_checked : box12112_28_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram830_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram832_run box12112_28_gram832_left_eq box12112_28_gram832_right_eq box12112_28_gram833_checked box12112_28_gram834_checked

def box12112_28_gram830 : Tree 12 := .split 8 0xb263b37293629271b263916265326132 2 8 (-130234429369521) box12112_28_gram831 box12112_28_gram832
private theorem box12112_28_gram830_checked : box12112_28_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram824_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram830_run box12112_28_gram830_left_eq box12112_28_gram830_right_eq box12112_28_gram831_checked box12112_28_gram832_checked

def box12112_28_gram824 : Tree 12 := .split 14 0x927175217285752172857521728371834253b1628152813251322130 3 6 (56241106166754) box12112_28_gram825 box12112_28_gram830
private theorem box12112_28_gram824_checked : box12112_28_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram810_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram824_run box12112_28_gram824_left_eq box12112_28_gram824_right_eq box12112_28_gram825_checked box12112_28_gram830_checked

def box12112_28_gram810 : Tree 12 := .split 0 0x0 2 3 (65499201282187) box12112_28_gram811 box12112_28_gram824
private theorem box12112_28_gram810_checked : box12112_28_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram798_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram810_run box12112_28_gram810_left_eq box12112_28_gram810_right_eq box12112_28_gram811_checked box12112_28_gram824_checked

def box12112_28_gram798 : Tree 12 := .split 3 0x516265326132 2 8 (-141507325715166) box12112_28_gram799 box12112_28_gram810
theorem box12112_28_gram798_checked : box12112_28_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram764_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram798_run box12112_28_gram798_left_eq box12112_28_gram798_right_eq box12112_28_gram799_checked box12112_28_gram810_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
