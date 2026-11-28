module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram618_right.bind (run row12112Orientation.signs 8 0x32107283213032104253658282312130))).map Grid.toRows)
private def box12112_24_gram848_run0 : Option (Grid 12) := box12112_24_gram848_run0Rows.map Grid.ofRows
private theorem box12112_24_gram848_run0_eq : (box12112_24_gram618_right.bind (run row12112Orientation.signs 8 0x32107283213032104253658282312130)) = box12112_24_gram848_run0 := by decide +kernel

private theorem box12112_24_gram848_run : box12112_24_gram618_right.bind (run row12112Orientation.signs 8 0x32107283213032104253658282312130) = box12112_24_gram848_run0 :=
  box12112_24_gram848_run0_eq

private def box12112_24_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram848_run0 0 0 3 6 (66548568056155) false).map Grid.toRows)
private def box12112_24_gram848_left : Option (Grid 12) := box12112_24_gram848_leftRows.map Grid.ofRows
private theorem box12112_24_gram848_left_eq : splitChild? row12112Orientation.signs box12112_24_gram848_run0 0 0 3 6 (66548568056155) false = box12112_24_gram848_left := by decide +kernel

private def box12112_24_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram848_run0 0 0 3 6 (66548568056155) true).map Grid.toRows)
private def box12112_24_gram848_right : Option (Grid 12) := box12112_24_gram848_rightRows.map Grid.ofRows
private theorem box12112_24_gram848_right_eq : splitChild? row12112Orientation.signs box12112_24_gram848_run0 0 0 3 6 (66548568056155) true = box12112_24_gram848_right := by decide +kernel

private def box12112_24_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram848_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_24_gram849_run0 : Option (Grid 12) := box12112_24_gram849_run0Rows.map Grid.ofRows
private theorem box12112_24_gram849_run0_eq : (box12112_24_gram848_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_24_gram849_run0 := by decide +kernel

private theorem box12112_24_gram849_run : box12112_24_gram848_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_24_gram849_run0 :=
  box12112_24_gram849_run0_eq

private def box12112_24_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram849_run0 0 0 3 6 (42905690736319) false).map Grid.toRows)
private def box12112_24_gram849_left : Option (Grid 12) := box12112_24_gram849_leftRows.map Grid.ofRows
private theorem box12112_24_gram849_left_eq : splitChild? row12112Orientation.signs box12112_24_gram849_run0 0 0 3 6 (42905690736319) false = box12112_24_gram849_left := by decide +kernel

private def box12112_24_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram849_run0 0 0 3 6 (42905690736319) true).map Grid.toRows)
private def box12112_24_gram849_right : Option (Grid 12) := box12112_24_gram849_rightRows.map Grid.ofRows
private theorem box12112_24_gram849_right_eq : splitChild? row12112Orientation.signs box12112_24_gram849_run0 0 0 3 6 (42905690736319) true = box12112_24_gram849_right := by decide +kernel

private def box12112_24_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram849_left.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_24_gram850_run0 : Option (Grid 12) := box12112_24_gram850_run0Rows.map Grid.ofRows
private theorem box12112_24_gram850_run0_eq : (box12112_24_gram849_left.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_24_gram850_run0 := by decide +kernel

private theorem box12112_24_gram850_run : box12112_24_gram849_left.bind (run row12112Orientation.signs 2 0x86736032) = box12112_24_gram850_run0 :=
  box12112_24_gram850_run0_eq

private def box12112_24_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram850_run0 0 0 2 8 (-134250064966538) false).map Grid.toRows)
private def box12112_24_gram850_left : Option (Grid 12) := box12112_24_gram850_leftRows.map Grid.ofRows
private theorem box12112_24_gram850_left_eq : splitChild? row12112Orientation.signs box12112_24_gram850_run0 0 0 2 8 (-134250064966538) false = box12112_24_gram850_left := by decide +kernel

private def box12112_24_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram850_run0 0 0 2 8 (-134250064966538) true).map Grid.toRows)
private def box12112_24_gram850_right : Option (Grid 12) := box12112_24_gram850_rightRows.map Grid.ofRows
private theorem box12112_24_gram850_right_eq : splitChild? row12112Orientation.signs box12112_24_gram850_run0 0 0 2 8 (-134250064966538) true = box12112_24_gram850_right := by decide +kernel

private def box12112_24_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram850_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram851_run0 : Option (Grid 12) := box12112_24_gram851_run0Rows.map Grid.ofRows
private theorem box12112_24_gram851_run0_eq : (box12112_24_gram850_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram851_run0 := by decide +kernel

private theorem box12112_24_gram851_run : box12112_24_gram850_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram851_run0 :=
  box12112_24_gram851_run0_eq

def box12112_24_gram851 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram851_checked : box12112_24_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram850_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram851_run (by decide +kernel)

private def box12112_24_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram850_right.bind (run row12112Orientation.signs 8 0x72857521728575215132512050636582))).map Grid.toRows)
private def box12112_24_gram852_run0 : Option (Grid 12) := box12112_24_gram852_run0Rows.map Grid.ofRows
private theorem box12112_24_gram852_run0_eq : (box12112_24_gram850_right.bind (run row12112Orientation.signs 8 0x72857521728575215132512050636582)) = box12112_24_gram852_run0 := by decide +kernel

private theorem box12112_24_gram852_run : box12112_24_gram850_right.bind (run row12112Orientation.signs 8 0x72857521728575215132512050636582) = box12112_24_gram852_run0 :=
  box12112_24_gram852_run0_eq

private def box12112_24_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram852_run0 0 0 2 3 (92539625194089) false).map Grid.toRows)
private def box12112_24_gram852_left : Option (Grid 12) := box12112_24_gram852_leftRows.map Grid.ofRows
private theorem box12112_24_gram852_left_eq : splitChild? row12112Orientation.signs box12112_24_gram852_run0 0 0 2 3 (92539625194089) false = box12112_24_gram852_left := by decide +kernel

private def box12112_24_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram852_run0 0 0 2 3 (92539625194089) true).map Grid.toRows)
private def box12112_24_gram852_right : Option (Grid 12) := box12112_24_gram852_rightRows.map Grid.ofRows
private theorem box12112_24_gram852_right_eq : splitChild? row12112Orientation.signs box12112_24_gram852_run0 0 0 2 3 (92539625194089) true = box12112_24_gram852_right := by decide +kernel

private def box12112_24_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram852_left.bind (run row12112Orientation.signs 19 0x6321619464304063403143214210439140319382439192717283918393628132603292712130))).map Grid.toRows)
private def box12112_24_gram853_run0 : Option (Grid 12) := box12112_24_gram853_run0Rows.map Grid.ofRows
private theorem box12112_24_gram853_run0_eq : (box12112_24_gram852_left.bind (run row12112Orientation.signs 19 0x6321619464304063403143214210439140319382439192717283918393628132603292712130)) = box12112_24_gram853_run0 := by decide +kernel

private theorem box12112_24_gram853_run : box12112_24_gram852_left.bind (run row12112Orientation.signs 19 0x6321619464304063403143214210439140319382439192717283918393628132603292712130) = box12112_24_gram853_run0 :=
  box12112_24_gram853_run0_eq

def box12112_24_gram853 : Tree 12 := .close 19 0x6321619464304063403143214210439140319382439192717283918393628132603292712130
private theorem box12112_24_gram853_checked : box12112_24_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram852_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram853_run (by decide +kernel)

private def box12112_24_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram852_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram854_run0 : Option (Grid 12) := box12112_24_gram854_run0Rows.map Grid.ofRows
private theorem box12112_24_gram854_run0_eq : (box12112_24_gram852_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram854_run0 := by decide +kernel

private theorem box12112_24_gram854_run : box12112_24_gram852_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram854_run0 :=
  box12112_24_gram854_run0_eq

def box12112_24_gram854 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram854_checked : box12112_24_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram852_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram854_run (by decide +kernel)

def box12112_24_gram852 : Tree 12 := .split 8 0x72857521728575215132512050636582 2 3 (92539625194089) box12112_24_gram853 box12112_24_gram854
private theorem box12112_24_gram852_checked : box12112_24_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram850_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram852_run box12112_24_gram852_left_eq box12112_24_gram852_right_eq box12112_24_gram853_checked box12112_24_gram854_checked

def box12112_24_gram850 : Tree 12 := .split 2 0x86736032 2 8 (-134250064966538) box12112_24_gram851 box12112_24_gram852
private theorem box12112_24_gram850_checked : box12112_24_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram849_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram850_run box12112_24_gram850_left_eq box12112_24_gram850_right_eq box12112_24_gram851_checked box12112_24_gram852_checked

private def box12112_24_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram849_right.bind (run row12112Orientation.signs 2 0x60326130))).map Grid.toRows)
private def box12112_24_gram855_run0 : Option (Grid 12) := box12112_24_gram855_run0Rows.map Grid.ofRows
private theorem box12112_24_gram855_run0_eq : (box12112_24_gram849_right.bind (run row12112Orientation.signs 2 0x60326130)) = box12112_24_gram855_run0 := by decide +kernel

private theorem box12112_24_gram855_run : box12112_24_gram849_right.bind (run row12112Orientation.signs 2 0x60326130) = box12112_24_gram855_run0 :=
  box12112_24_gram855_run0_eq

private def box12112_24_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram855_run0 0 0 2 8 (-134250064966538) false).map Grid.toRows)
private def box12112_24_gram855_left : Option (Grid 12) := box12112_24_gram855_leftRows.map Grid.ofRows
private theorem box12112_24_gram855_left_eq : splitChild? row12112Orientation.signs box12112_24_gram855_run0 0 0 2 8 (-134250064966538) false = box12112_24_gram855_left := by decide +kernel

private def box12112_24_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram855_run0 0 0 2 8 (-134250064966538) true).map Grid.toRows)
private def box12112_24_gram855_right : Option (Grid 12) := box12112_24_gram855_rightRows.map Grid.ofRows
private theorem box12112_24_gram855_right_eq : splitChild? row12112Orientation.signs box12112_24_gram855_run0 0 0 2 8 (-134250064966538) true = box12112_24_gram855_right := by decide +kernel

private def box12112_24_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram855_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram856_run0 : Option (Grid 12) := box12112_24_gram856_run0Rows.map Grid.ofRows
private theorem box12112_24_gram856_run0_eq : (box12112_24_gram855_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram856_run0 := by decide +kernel

private theorem box12112_24_gram856_run : box12112_24_gram855_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram856_run0 :=
  box12112_24_gram856_run0_eq

def box12112_24_gram856 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram856_checked : box12112_24_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram855_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram856_run (by decide +kernel)

private def box12112_24_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram855_right.bind (run row12112Orientation.signs 3 0x512050636582))).map Grid.toRows)
private def box12112_24_gram857_run0 : Option (Grid 12) := box12112_24_gram857_run0Rows.map Grid.ofRows
private theorem box12112_24_gram857_run0_eq : (box12112_24_gram855_right.bind (run row12112Orientation.signs 3 0x512050636582)) = box12112_24_gram857_run0 := by decide +kernel

private theorem box12112_24_gram857_run : box12112_24_gram855_right.bind (run row12112Orientation.signs 3 0x512050636582) = box12112_24_gram857_run0 :=
  box12112_24_gram857_run0_eq

private def box12112_24_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram857_run0 0 0 2 3 (92539625194089) false).map Grid.toRows)
private def box12112_24_gram857_left : Option (Grid 12) := box12112_24_gram857_leftRows.map Grid.ofRows
private theorem box12112_24_gram857_left_eq : splitChild? row12112Orientation.signs box12112_24_gram857_run0 0 0 2 3 (92539625194089) false = box12112_24_gram857_left := by decide +kernel

private def box12112_24_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram857_run0 0 0 2 3 (92539625194089) true).map Grid.toRows)
private def box12112_24_gram857_right : Option (Grid 12) := box12112_24_gram857_rightRows.map Grid.ofRows
private theorem box12112_24_gram857_right_eq : splitChild? row12112Orientation.signs box12112_24_gram857_run0 0 0 2 3 (92539625194089) true = box12112_24_gram857_right := by decide +kernel

private def box12112_24_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram857_left.bind (run row12112Orientation.signs 19 0x4210403143919271728591839362927175217283918371839362b16281326132513292712130))).map Grid.toRows)
private def box12112_24_gram858_run0 : Option (Grid 12) := box12112_24_gram858_run0Rows.map Grid.ofRows
private theorem box12112_24_gram858_run0_eq : (box12112_24_gram857_left.bind (run row12112Orientation.signs 19 0x4210403143919271728591839362927175217283918371839362b16281326132513292712130)) = box12112_24_gram858_run0 := by decide +kernel

private theorem box12112_24_gram858_run : box12112_24_gram857_left.bind (run row12112Orientation.signs 19 0x4210403143919271728591839362927175217283918371839362b16281326132513292712130) = box12112_24_gram858_run0 :=
  box12112_24_gram858_run0_eq

private def box12112_24_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram858_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram858_left : Option (Grid 12) := box12112_24_gram858_leftRows.map Grid.ofRows
private theorem box12112_24_gram858_left_eq : splitChild? row12112Orientation.signs box12112_24_gram858_run0 0 0 3 6 (54727129396237) false = box12112_24_gram858_left := by decide +kernel

private def box12112_24_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram858_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram858_right : Option (Grid 12) := box12112_24_gram858_rightRows.map Grid.ofRows
private theorem box12112_24_gram858_right_eq : splitChild? row12112Orientation.signs box12112_24_gram858_run0 0 0 3 6 (54727129396237) true = box12112_24_gram858_right := by decide +kernel

private def box12112_24_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram858_left.bind (run row12112Orientation.signs 13 0x6031632161946430406340314321643043919183936261326032))).map Grid.toRows)
private def box12112_24_gram859_run0 : Option (Grid 12) := box12112_24_gram859_run0Rows.map Grid.ofRows
private theorem box12112_24_gram859_run0_eq : (box12112_24_gram858_left.bind (run row12112Orientation.signs 13 0x6031632161946430406340314321643043919183936261326032)) = box12112_24_gram859_run0 := by decide +kernel

private theorem box12112_24_gram859_run : box12112_24_gram858_left.bind (run row12112Orientation.signs 13 0x6031632161946430406340314321643043919183936261326032) = box12112_24_gram859_run0 :=
  box12112_24_gram859_run0_eq

def box12112_24_gram859 : Tree 12 := .close 13 0x6031632161946430406340314321643043919183936261326032
private theorem box12112_24_gram859_checked : box12112_24_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram858_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram859_run (by decide +kernel)

private def box12112_24_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram858_right.bind (run row12112Orientation.signs 23 0xb241b4214230b2634263b372b172b432403143214296b263b372643040314321b263b37243919183b26393626032))).map Grid.toRows)
private def box12112_24_gram860_run0 : Option (Grid 12) := box12112_24_gram860_run0Rows.map Grid.ofRows
private theorem box12112_24_gram860_run0_eq : (box12112_24_gram858_right.bind (run row12112Orientation.signs 23 0xb241b4214230b2634263b372b172b432403143214296b263b372643040314321b263b37243919183b26393626032)) = box12112_24_gram860_run0 := by decide +kernel

private theorem box12112_24_gram860_run : box12112_24_gram858_right.bind (run row12112Orientation.signs 23 0xb241b4214230b2634263b372b172b432403143214296b263b372643040314321b263b37243919183b26393626032) = box12112_24_gram860_run0 :=
  box12112_24_gram860_run0_eq

def box12112_24_gram860 : Tree 12 := .close 23 0xb241b4214230b2634263b372b172b432403143214296b263b372643040314321b263b37243919183b26393626032
private theorem box12112_24_gram860_checked : box12112_24_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram858_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram860_run (by decide +kernel)

def box12112_24_gram858 : Tree 12 := .split 19 0x4210403143919271728591839362927175217283918371839362b16281326132513292712130 3 6 (54727129396237) box12112_24_gram859 box12112_24_gram860
private theorem box12112_24_gram858_checked : box12112_24_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram857_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram858_run box12112_24_gram858_left_eq box12112_24_gram858_right_eq box12112_24_gram859_checked box12112_24_gram860_checked

private def box12112_24_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram857_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram861_run0 : Option (Grid 12) := box12112_24_gram861_run0Rows.map Grid.ofRows
private theorem box12112_24_gram861_run0_eq : (box12112_24_gram857_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram861_run0 := by decide +kernel

private theorem box12112_24_gram861_run : box12112_24_gram857_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram861_run0 :=
  box12112_24_gram861_run0_eq

def box12112_24_gram861 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram861_checked : box12112_24_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram857_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram861_run (by decide +kernel)

def box12112_24_gram857 : Tree 12 := .split 3 0x512050636582 2 3 (92539625194089) box12112_24_gram858 box12112_24_gram861
private theorem box12112_24_gram857_checked : box12112_24_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram855_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram857_run box12112_24_gram857_left_eq box12112_24_gram857_right_eq box12112_24_gram858_checked box12112_24_gram861_checked

def box12112_24_gram855 : Tree 12 := .split 2 0x60326130 2 8 (-134250064966538) box12112_24_gram856 box12112_24_gram857
private theorem box12112_24_gram855_checked : box12112_24_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram849_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram855_run box12112_24_gram855_left_eq box12112_24_gram855_right_eq box12112_24_gram856_checked box12112_24_gram857_checked

def box12112_24_gram849 : Tree 12 := .split 1 0x6032 3 6 (42905690736319) box12112_24_gram850 box12112_24_gram855
private theorem box12112_24_gram849_checked : box12112_24_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram848_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram849_run box12112_24_gram849_left_eq box12112_24_gram849_right_eq box12112_24_gram850_checked box12112_24_gram855_checked

private def box12112_24_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram848_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_24_gram862_run0 : Option (Grid 12) := box12112_24_gram862_run0Rows.map Grid.ofRows
private theorem box12112_24_gram862_run0_eq : (box12112_24_gram848_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_24_gram862_run0 := by decide +kernel

private theorem box12112_24_gram862_run : box12112_24_gram848_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_24_gram862_run0 :=
  box12112_24_gram862_run0_eq

private def box12112_24_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram862_run0 0 0 3 6 (90191445375991) false).map Grid.toRows)
private def box12112_24_gram862_left : Option (Grid 12) := box12112_24_gram862_leftRows.map Grid.ofRows
private theorem box12112_24_gram862_left_eq : splitChild? row12112Orientation.signs box12112_24_gram862_run0 0 0 3 6 (90191445375991) false = box12112_24_gram862_left := by decide +kernel

private def box12112_24_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram862_run0 0 0 3 6 (90191445375991) true).map Grid.toRows)
private def box12112_24_gram862_right : Option (Grid 12) := box12112_24_gram862_rightRows.map Grid.ofRows
private theorem box12112_24_gram862_right_eq : splitChild? row12112Orientation.signs box12112_24_gram862_run0 0 0 3 6 (90191445375991) true = box12112_24_gram862_right := by decide +kernel

private def box12112_24_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram862_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_24_gram863_run0 : Option (Grid 12) := box12112_24_gram863_run0Rows.map Grid.ofRows
private theorem box12112_24_gram863_run0_eq : (box12112_24_gram862_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_24_gram863_run0 := by decide +kernel

private theorem box12112_24_gram863_run : box12112_24_gram862_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_24_gram863_run0 :=
  box12112_24_gram863_run0_eq

private def box12112_24_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram863_run0 0 0 2 8 (-134250064966538) false).map Grid.toRows)
private def box12112_24_gram863_left : Option (Grid 12) := box12112_24_gram863_leftRows.map Grid.ofRows
private theorem box12112_24_gram863_left_eq : splitChild? row12112Orientation.signs box12112_24_gram863_run0 0 0 2 8 (-134250064966538) false = box12112_24_gram863_left := by decide +kernel

private def box12112_24_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram863_run0 0 0 2 8 (-134250064966538) true).map Grid.toRows)
private def box12112_24_gram863_right : Option (Grid 12) := box12112_24_gram863_rightRows.map Grid.ofRows
private theorem box12112_24_gram863_right_eq : splitChild? row12112Orientation.signs box12112_24_gram863_run0 0 0 2 8 (-134250064966538) true = box12112_24_gram863_right := by decide +kernel

private def box12112_24_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram863_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram864_run0 : Option (Grid 12) := box12112_24_gram864_run0Rows.map Grid.ofRows
private theorem box12112_24_gram864_run0_eq : (box12112_24_gram863_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram864_run0 := by decide +kernel

private theorem box12112_24_gram864_run : box12112_24_gram863_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram864_run0 :=
  box12112_24_gram864_run0_eq

def box12112_24_gram864 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram864_checked : box12112_24_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram863_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram864_run (by decide +kernel)

private theorem box12112_24_gram865_run : box12112_24_gram863_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram863_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram863_right

private def box12112_24_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram863_right 0 0 2 3 (92539625194089) false).map Grid.toRows)
private def box12112_24_gram865_left : Option (Grid 12) := box12112_24_gram865_leftRows.map Grid.ofRows
private theorem box12112_24_gram865_left_eq : splitChild? row12112Orientation.signs box12112_24_gram863_right 0 0 2 3 (92539625194089) false = box12112_24_gram865_left := by decide +kernel

private def box12112_24_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram863_right 0 0 2 3 (92539625194089) true).map Grid.toRows)
private def box12112_24_gram865_right : Option (Grid 12) := box12112_24_gram865_rightRows.map Grid.ofRows
private theorem box12112_24_gram865_right_eq : splitChild? row12112Orientation.signs box12112_24_gram863_right 0 0 2 3 (92539625194089) true = box12112_24_gram865_right := by decide +kernel

private def box12112_24_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram865_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b26342104031728543917521728371839362b162916281326132513292712130))).map Grid.toRows)
private def box12112_24_gram866_run0 : Option (Grid 12) := box12112_24_gram866_run0Rows.map Grid.ofRows
private theorem box12112_24_gram866_run0_eq : (box12112_24_gram865_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b26342104031728543917521728371839362b162916281326132513292712130)) = box12112_24_gram866_run0 := by decide +kernel

private theorem box12112_24_gram866_run : box12112_24_gram865_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b26342104031728543917521728371839362b162916281326132513292712130) = box12112_24_gram866_run0 :=
  box12112_24_gram866_run0_eq

private def box12112_24_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram866_run0 0 0 3 6 (78370006716073) false).map Grid.toRows)
private def box12112_24_gram866_left : Option (Grid 12) := box12112_24_gram866_leftRows.map Grid.ofRows
private theorem box12112_24_gram866_left_eq : splitChild? row12112Orientation.signs box12112_24_gram866_run0 0 0 3 6 (78370006716073) false = box12112_24_gram866_left := by decide +kernel

private def box12112_24_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram866_run0 0 0 3 6 (78370006716073) true).map Grid.toRows)
private def box12112_24_gram866_right : Option (Grid 12) := box12112_24_gram866_rightRows.map Grid.ofRows
private theorem box12112_24_gram866_right_eq : splitChild? row12112Orientation.signs box12112_24_gram866_run0 0 0 3 6 (78370006716073) true = box12112_24_gram866_right := by decide +kernel

private def box12112_24_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram866_left.bind (run row12112Orientation.signs 7 0x4210403143919362916261326032))).map Grid.toRows)
private def box12112_24_gram867_run0 : Option (Grid 12) := box12112_24_gram867_run0Rows.map Grid.ofRows
private theorem box12112_24_gram867_run0_eq : (box12112_24_gram866_left.bind (run row12112Orientation.signs 7 0x4210403143919362916261326032)) = box12112_24_gram867_run0 := by decide +kernel

private theorem box12112_24_gram867_run : box12112_24_gram866_left.bind (run row12112Orientation.signs 7 0x4210403143919362916261326032) = box12112_24_gram867_run0 :=
  box12112_24_gram867_run0_eq

private def box12112_24_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram867_run0 0 0 2 8 (-125873530848177) false).map Grid.toRows)
private def box12112_24_gram867_left : Option (Grid 12) := box12112_24_gram867_leftRows.map Grid.ofRows
private theorem box12112_24_gram867_left_eq : splitChild? row12112Orientation.signs box12112_24_gram867_run0 0 0 2 8 (-125873530848177) false = box12112_24_gram867_left := by decide +kernel

private def box12112_24_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram867_run0 0 0 2 8 (-125873530848177) true).map Grid.toRows)
private def box12112_24_gram867_right : Option (Grid 12) := box12112_24_gram867_rightRows.map Grid.ofRows
private theorem box12112_24_gram867_right_eq : splitChild? row12112Orientation.signs box12112_24_gram867_run0 0 0 2 8 (-125873530848177) true = box12112_24_gram867_right := by decide +kernel

private def box12112_24_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram867_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram868_run0 : Option (Grid 12) := box12112_24_gram868_run0Rows.map Grid.ofRows
private theorem box12112_24_gram868_run0_eq : (box12112_24_gram867_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram868_run0 := by decide +kernel

private theorem box12112_24_gram868_run : box12112_24_gram867_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram868_run0 :=
  box12112_24_gram868_run0_eq

def box12112_24_gram868 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram868_checked : box12112_24_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram867_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram868_run (by decide +kernel)

private def box12112_24_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram867_right.bind (run row12112Orientation.signs 26 0xb162b142b241b42142304296b172b43240314321643042304210b263b37240314321b263b3724391b263b372936292717285b263))).map Grid.toRows)
private def box12112_24_gram869_run0 : Option (Grid 12) := box12112_24_gram869_run0Rows.map Grid.ofRows
private theorem box12112_24_gram869_run0_eq : (box12112_24_gram867_right.bind (run row12112Orientation.signs 26 0xb162b142b241b42142304296b172b43240314321643042304210b263b37240314321b263b3724391b263b372936292717285b263)) = box12112_24_gram869_run0 := by decide +kernel

private theorem box12112_24_gram869_run : box12112_24_gram867_right.bind (run row12112Orientation.signs 26 0xb162b142b241b42142304296b172b43240314321643042304210b263b37240314321b263b3724391b263b372936292717285b263) = box12112_24_gram869_run0 :=
  box12112_24_gram869_run0_eq

def box12112_24_gram869 : Tree 12 := .close 26 0xb162b142b241b42142304296b172b43240314321643042304210b263b37240314321b263b3724391b263b372936292717285b263
private theorem box12112_24_gram869_checked : box12112_24_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram867_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram869_run (by decide +kernel)

def box12112_24_gram867 : Tree 12 := .split 7 0x4210403143919362916261326032 2 8 (-125873530848177) box12112_24_gram868 box12112_24_gram869
private theorem box12112_24_gram867_checked : box12112_24_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram866_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram867_run box12112_24_gram867_left_eq box12112_24_gram867_right_eq box12112_24_gram868_checked box12112_24_gram869_checked

private def box12112_24_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram866_right.bind (run row12112Orientation.signs 32 0x6194917474b2b241b42174216430423042967483b2638453b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032))).map Grid.toRows)
private def box12112_24_gram870_run0 : Option (Grid 12) := box12112_24_gram870_run0Rows.map Grid.ofRows
private theorem box12112_24_gram870_run0_eq : (box12112_24_gram866_right.bind (run row12112Orientation.signs 32 0x6194917474b2b241b42174216430423042967483b2638453b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032)) = box12112_24_gram870_run0 := by decide +kernel

private def box12112_24_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram870_run0.bind (run row12112Orientation.signs 1 0x6194))).map Grid.toRows)
private def box12112_24_gram870_run32 : Option (Grid 12) := box12112_24_gram870_run32Rows.map Grid.ofRows
private theorem box12112_24_gram870_run32_eq : (box12112_24_gram870_run0.bind (run row12112Orientation.signs 1 0x6194)) = box12112_24_gram870_run32 := by decide +kernel

private theorem box12112_24_gram870_run : box12112_24_gram866_right.bind (run row12112Orientation.signs 33 0x6194917474b2b241b42174216430423042967483b2638453b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032) = box12112_24_gram870_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x6194917474b2b241b42174216430423042967483b2638453b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032 box12112_24_gram870_run0_eq (box12112_24_gram870_run32_eq)

def box12112_24_gram870 : Tree 12 := .close 33 0x6194917474b2b241b42174216430423042967483b2638453b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032
private theorem box12112_24_gram870_checked : box12112_24_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram866_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram870_run (by decide +kernel)

def box12112_24_gram866 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b26342104031728543917521728371839362b162916281326132513292712130 3 6 (78370006716073) box12112_24_gram867 box12112_24_gram870
private theorem box12112_24_gram866_checked : box12112_24_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram865_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram866_run box12112_24_gram866_left_eq box12112_24_gram866_right_eq box12112_24_gram867_checked box12112_24_gram870_checked

private def box12112_24_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram865_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram871_run0 : Option (Grid 12) := box12112_24_gram871_run0Rows.map Grid.ofRows
private theorem box12112_24_gram871_run0_eq : (box12112_24_gram865_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram871_run0 := by decide +kernel

private theorem box12112_24_gram871_run : box12112_24_gram865_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram871_run0 :=
  box12112_24_gram871_run0_eq

def box12112_24_gram871 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram871_checked : box12112_24_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram865_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram871_run (by decide +kernel)

def box12112_24_gram865 : Tree 12 := .split 0 0x0 2 3 (92539625194089) box12112_24_gram866 box12112_24_gram871
private theorem box12112_24_gram865_checked : box12112_24_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram863_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram865_run box12112_24_gram865_left_eq box12112_24_gram865_right_eq box12112_24_gram866_checked box12112_24_gram871_checked

def box12112_24_gram863 : Tree 12 := .split 4 0x5120506365326032 2 8 (-134250064966538) box12112_24_gram864 box12112_24_gram865
private theorem box12112_24_gram863_checked : box12112_24_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram862_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram863_run box12112_24_gram863_left_eq box12112_24_gram863_right_eq box12112_24_gram864_checked box12112_24_gram865_checked

private def box12112_24_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram862_right.bind (run row12112Orientation.signs 6 0xb1205120b063506365326032))).map Grid.toRows)
private def box12112_24_gram872_run0 : Option (Grid 12) := box12112_24_gram872_run0Rows.map Grid.ofRows
private theorem box12112_24_gram872_run0_eq : (box12112_24_gram862_right.bind (run row12112Orientation.signs 6 0xb1205120b063506365326032)) = box12112_24_gram872_run0 := by decide +kernel

private theorem box12112_24_gram872_run : box12112_24_gram862_right.bind (run row12112Orientation.signs 6 0xb1205120b063506365326032) = box12112_24_gram872_run0 :=
  box12112_24_gram872_run0_eq

private def box12112_24_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram872_run0 0 0 2 8 (-134250064966538) false).map Grid.toRows)
private def box12112_24_gram872_left : Option (Grid 12) := box12112_24_gram872_leftRows.map Grid.ofRows
private theorem box12112_24_gram872_left_eq : splitChild? row12112Orientation.signs box12112_24_gram872_run0 0 0 2 8 (-134250064966538) false = box12112_24_gram872_left := by decide +kernel

private def box12112_24_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram872_run0 0 0 2 8 (-134250064966538) true).map Grid.toRows)
private def box12112_24_gram872_right : Option (Grid 12) := box12112_24_gram872_rightRows.map Grid.ofRows
private theorem box12112_24_gram872_right_eq : splitChild? row12112Orientation.signs box12112_24_gram872_run0 0 0 2 8 (-134250064966538) true = box12112_24_gram872_right := by decide +kernel

private def box12112_24_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram872_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram873_run0 : Option (Grid 12) := box12112_24_gram873_run0Rows.map Grid.ofRows
private theorem box12112_24_gram873_run0_eq : (box12112_24_gram872_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram873_run0 := by decide +kernel

private theorem box12112_24_gram873_run : box12112_24_gram872_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram873_run0 :=
  box12112_24_gram873_run0_eq

def box12112_24_gram873 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram873_checked : box12112_24_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram872_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram873_run (by decide +kernel)

private theorem box12112_24_gram874_run : box12112_24_gram872_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram872_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram872_right

private def box12112_24_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram872_right 0 0 2 3 (92539625194089) false).map Grid.toRows)
private def box12112_24_gram874_left : Option (Grid 12) := box12112_24_gram874_leftRows.map Grid.ofRows
private theorem box12112_24_gram874_left_eq : splitChild? row12112Orientation.signs box12112_24_gram872_right 0 0 2 3 (92539625194089) false = box12112_24_gram874_left := by decide +kernel

private def box12112_24_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram872_right 0 0 2 3 (92539625194089) true).map Grid.toRows)
private def box12112_24_gram874_right : Option (Grid 12) := box12112_24_gram874_rightRows.map Grid.ofRows
private theorem box12112_24_gram874_right_eq : splitChild? row12112Orientation.signs box12112_24_gram872_right 0 0 2 3 (92539625194089) true = box12112_24_gram874_right := by decide +kernel

private def box12112_24_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram874_left.bind (run row12112Orientation.signs 21 0x4210b263b3724031b263b372b3624391b263b37293629271728575217283b26391626132513292712130))).map Grid.toRows)
private def box12112_24_gram875_run0 : Option (Grid 12) := box12112_24_gram875_run0Rows.map Grid.ofRows
private theorem box12112_24_gram875_run0_eq : (box12112_24_gram874_left.bind (run row12112Orientation.signs 21 0x4210b263b3724031b263b372b3624391b263b37293629271728575217283b26391626132513292712130)) = box12112_24_gram875_run0 := by decide +kernel

private theorem box12112_24_gram875_run : box12112_24_gram874_left.bind (run row12112Orientation.signs 21 0x4210b263b3724031b263b372b3624391b263b37293629271728575217283b26391626132513292712130) = box12112_24_gram875_run0 :=
  box12112_24_gram875_run0_eq

private def box12112_24_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram875_run0 0 0 3 6 (102012884035909) false).map Grid.toRows)
private def box12112_24_gram875_left : Option (Grid 12) := box12112_24_gram875_leftRows.map Grid.ofRows
private theorem box12112_24_gram875_left_eq : splitChild? row12112Orientation.signs box12112_24_gram875_run0 0 0 3 6 (102012884035909) false = box12112_24_gram875_left := by decide +kernel

private def box12112_24_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram875_run0 0 0 3 6 (102012884035909) true).map Grid.toRows)
private def box12112_24_gram875_right : Option (Grid 12) := box12112_24_gram875_rightRows.map Grid.ofRows
private theorem box12112_24_gram875_right_eq : splitChild? row12112Orientation.signs box12112_24_gram875_run0 0 0 3 6 (102012884035909) true = box12112_24_gram875_right := by decide +kernel

private def box12112_24_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram875_left.bind (run row12112Orientation.signs 23 0xb241b4214296b172645154bab563b263b372b362b432432142304210b263b37240314321b2634391936265326132))).map Grid.toRows)
private def box12112_24_gram876_run0 : Option (Grid 12) := box12112_24_gram876_run0Rows.map Grid.ofRows
private theorem box12112_24_gram876_run0_eq : (box12112_24_gram875_left.bind (run row12112Orientation.signs 23 0xb241b4214296b172645154bab563b263b372b362b432432142304210b263b37240314321b2634391936265326132)) = box12112_24_gram876_run0 := by decide +kernel

private theorem box12112_24_gram876_run : box12112_24_gram875_left.bind (run row12112Orientation.signs 23 0xb241b4214296b172645154bab563b263b372b362b432432142304210b263b37240314321b2634391936265326132) = box12112_24_gram876_run0 :=
  box12112_24_gram876_run0_eq

def box12112_24_gram876 : Tree 12 := .close 23 0xb241b4214296b172645154bab563b263b372b362b432432142304210b263b37240314321b2634391936265326132
private theorem box12112_24_gram876_checked : box12112_24_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram875_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram876_run (by decide +kernel)

private def box12112_24_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram875_right.bind (run row12112Orientation.signs 32 0x6194917474b242b16451b241b4217421423054ba42967483b172b432b1326451403143214230421054bab563b2638453b372b362b43240314321b2637263b372b36243917683b263b372b362916265326132))).map Grid.toRows)
private def box12112_24_gram877_run0 : Option (Grid 12) := box12112_24_gram877_run0Rows.map Grid.ofRows
private theorem box12112_24_gram877_run0_eq : (box12112_24_gram875_right.bind (run row12112Orientation.signs 32 0x6194917474b242b16451b241b4217421423054ba42967483b172b432b1326451403143214230421054bab563b2638453b372b362b43240314321b2637263b372b36243917683b263b372b362916265326132)) = box12112_24_gram877_run0 := by decide +kernel

private def box12112_24_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram877_run0.bind (run row12112Orientation.signs 9 0x6194917474b242b16451b241b42174214230))).map Grid.toRows)
private def box12112_24_gram877_run32 : Option (Grid 12) := box12112_24_gram877_run32Rows.map Grid.ofRows
private theorem box12112_24_gram877_run32_eq : (box12112_24_gram877_run0.bind (run row12112Orientation.signs 9 0x6194917474b242b16451b241b42174214230)) = box12112_24_gram877_run32 := by decide +kernel

private theorem box12112_24_gram877_run : box12112_24_gram875_right.bind (run row12112Orientation.signs 41 0x6194917474b242b16451b241b4217421423054ba42967483b172b432b1326451403143214230421054bab563b2638453b372b362b43240314321b2637263b372b36243917683b263b372b362916265326132) = box12112_24_gram877_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x6194917474b242b16451b241b4217421423054ba42967483b172b432b1326451403143214230421054bab563b2638453b372b362b43240314321b2637263b372b36243917683b263b372b362916265326132 box12112_24_gram877_run0_eq (box12112_24_gram877_run32_eq)

def box12112_24_gram877 : Tree 12 := .close 41 0x6194917474b242b16451b241b4217421423054ba42967483b172b432b1326451403143214230421054bab563b2638453b372b362b43240314321b2637263b372b36243917683b263b372b362916265326132
private theorem box12112_24_gram877_checked : box12112_24_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram875_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram877_run (by decide +kernel)

def box12112_24_gram875 : Tree 12 := .split 21 0x4210b263b3724031b263b372b3624391b263b37293629271728575217283b26391626132513292712130 3 6 (102012884035909) box12112_24_gram876 box12112_24_gram877
private theorem box12112_24_gram875_checked : box12112_24_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram874_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram875_run box12112_24_gram875_left_eq box12112_24_gram875_right_eq box12112_24_gram876_checked box12112_24_gram877_checked

private def box12112_24_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram874_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram878_run0 : Option (Grid 12) := box12112_24_gram878_run0Rows.map Grid.ofRows
private theorem box12112_24_gram878_run0_eq : (box12112_24_gram874_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram878_run0 := by decide +kernel

private theorem box12112_24_gram878_run : box12112_24_gram874_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram878_run0 :=
  box12112_24_gram878_run0_eq

def box12112_24_gram878 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram878_checked : box12112_24_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram874_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram878_run (by decide +kernel)

def box12112_24_gram874 : Tree 12 := .split 0 0x0 2 3 (92539625194089) box12112_24_gram875 box12112_24_gram878
private theorem box12112_24_gram874_checked : box12112_24_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram872_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram874_run box12112_24_gram874_left_eq box12112_24_gram874_right_eq box12112_24_gram875_checked box12112_24_gram878_checked

def box12112_24_gram872 : Tree 12 := .split 6 0xb1205120b063506365326032 2 8 (-134250064966538) box12112_24_gram873 box12112_24_gram874
private theorem box12112_24_gram872_checked : box12112_24_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram862_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram872_run box12112_24_gram872_left_eq box12112_24_gram872_right_eq box12112_24_gram873_checked box12112_24_gram874_checked

def box12112_24_gram862 : Tree 12 := .split 1 0x6130 3 6 (90191445375991) box12112_24_gram863 box12112_24_gram872
private theorem box12112_24_gram862_checked : box12112_24_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram848_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram862_run box12112_24_gram862_left_eq box12112_24_gram862_right_eq box12112_24_gram863_checked box12112_24_gram872_checked

def box12112_24_gram848 : Tree 12 := .split 8 0x32107283213032104253658282312130 3 6 (66548568056155) box12112_24_gram849 box12112_24_gram862
theorem box12112_24_gram848_checked : box12112_24_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram618_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram848_run box12112_24_gram848_left_eq box12112_24_gram848_right_eq box12112_24_gram849_checked box12112_24_gram862_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
