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
private def box12112_31_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram856_right.bind (run row12112Orientation.signs 4 0xb162516265326132))).map Grid.toRows)
private def box12112_31_gram888_run0 : Option (Grid 12) := box12112_31_gram888_run0Rows.map Grid.ofRows
private theorem box12112_31_gram888_run0_eq : (box12112_31_gram856_right.bind (run row12112Orientation.signs 4 0xb162516265326132)) = box12112_31_gram888_run0 := by decide +kernel

private theorem box12112_31_gram888_run : box12112_31_gram856_right.bind (run row12112Orientation.signs 4 0xb162516265326132) = box12112_31_gram888_run0 :=
  box12112_31_gram888_run0_eq

private def box12112_31_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram888_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram888_left : Option (Grid 12) := box12112_31_gram888_leftRows.map Grid.ofRows
private theorem box12112_31_gram888_left_eq : splitChild? row12112Orientation.signs box12112_31_gram888_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram888_left := by decide +kernel

private def box12112_31_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram888_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram888_right : Option (Grid 12) := box12112_31_gram888_rightRows.map Grid.ofRows
private theorem box12112_31_gram888_right_eq : splitChild? row12112Orientation.signs box12112_31_gram888_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram888_right := by decide +kernel

private theorem box12112_31_gram889_run : box12112_31_gram888_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram888_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram888_left

private def box12112_31_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram888_left 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram889_left : Option (Grid 12) := box12112_31_gram889_leftRows.map Grid.ofRows
private theorem box12112_31_gram889_left_eq : splitChild? row12112Orientation.signs box12112_31_gram888_left 0 0 2 3 (65859129172348) false = box12112_31_gram889_left := by decide +kernel

private def box12112_31_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram888_left 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram889_right : Option (Grid 12) := box12112_31_gram889_rightRows.map Grid.ofRows
private theorem box12112_31_gram889_right_eq : splitChild? row12112Orientation.signs box12112_31_gram888_left 0 0 2 3 (65859129172348) true = box12112_31_gram889_right := by decide +kernel

private def box12112_31_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram889_left.bind (run row12112Orientation.signs 32 0xb263b372b263b3724210b263b3724031b263b3724391b26372859183b37293628132513292717521728591837183b873b26342535382b37293629271823175217283815281325132a0212130))).map Grid.toRows)
private def box12112_31_gram890_run0 : Option (Grid 12) := box12112_31_gram890_run0Rows.map Grid.ofRows
private theorem box12112_31_gram890_run0_eq : (box12112_31_gram889_left.bind (run row12112Orientation.signs 32 0xb263b372b263b3724210b263b3724031b263b3724391b26372859183b37293628132513292717521728591837183b873b26342535382b37293629271823175217283815281325132a0212130)) = box12112_31_gram890_run0 := by decide +kernel

private def box12112_31_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram890_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b3724210b263))).map Grid.toRows)
private def box12112_31_gram890_run32 : Option (Grid 12) := box12112_31_gram890_run32Rows.map Grid.ofRows
private theorem box12112_31_gram890_run32_eq : (box12112_31_gram890_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b3724210b263)) = box12112_31_gram890_run32 := by decide +kernel

private theorem box12112_31_gram890_run : box12112_31_gram889_left.bind (run row12112Orientation.signs 38 0xb263b372b263b3724210b263b3724031b263b3724391b26372859183b37293628132513292717521728591837183b873b26342535382b37293629271823175217283815281325132a0212130) = box12112_31_gram890_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263b372b263b3724210b263b3724031b263b3724391b26372859183b37293628132513292717521728591837183b873b26342535382b37293629271823175217283815281325132a0212130 box12112_31_gram890_run0_eq (box12112_31_gram890_run32_eq)

private def box12112_31_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram890_run32 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram890_left : Option (Grid 12) := box12112_31_gram890_leftRows.map Grid.ofRows
private theorem box12112_31_gram890_left_eq : splitChild? row12112Orientation.signs box12112_31_gram890_run32 0 0 3 6 (57385793225457) false = box12112_31_gram890_left := by decide +kernel

private def box12112_31_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram890_run32 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram890_right : Option (Grid 12) := box12112_31_gram890_rightRows.map Grid.ofRows
private theorem box12112_31_gram890_right_eq : splitChild? row12112Orientation.signs box12112_31_gram890_run32 0 0 3 6 (57385793225457) true = box12112_31_gram890_right := by decide +kernel

private def box12112_31_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram890_left.bind (run row12112Orientation.signs 32 0x91749783918374b29362b432927142517421432174ba54ba4296978374839183b563b263b3729362b43284914391927164514251a72154ba9183b563b263b3729362b43243919271a2519286a19491838673b263b37293628632763265326132))).map Grid.toRows)
private def box12112_31_gram891_run0 : Option (Grid 12) := box12112_31_gram891_run0Rows.map Grid.ofRows
private theorem box12112_31_gram891_run0_eq : (box12112_31_gram890_left.bind (run row12112Orientation.signs 32 0x91749783918374b29362b432927142517421432174ba54ba4296978374839183b563b263b3729362b43284914391927164514251a72154ba9183b563b263b3729362b43243919271a2519286a19491838673b263b37293628632763265326132)) = box12112_31_gram891_run0 := by decide +kernel

private def box12112_31_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram891_run0.bind (run row12112Orientation.signs 16 0x91749783918374b29362b432927142517421432174ba54ba4296978374839183))).map Grid.toRows)
private def box12112_31_gram891_run32 : Option (Grid 12) := box12112_31_gram891_run32Rows.map Grid.ofRows
private theorem box12112_31_gram891_run32_eq : (box12112_31_gram891_run0.bind (run row12112Orientation.signs 16 0x91749783918374b29362b432927142517421432174ba54ba4296978374839183)) = box12112_31_gram891_run32 := by decide +kernel

private theorem box12112_31_gram891_run : box12112_31_gram890_left.bind (run row12112Orientation.signs 48 0x91749783918374b29362b432927142517421432174ba54ba4296978374839183b563b263b3729362b43284914391927164514251a72154ba9183b563b263b3729362b43243919271a2519286a19491838673b263b37293628632763265326132) = box12112_31_gram891_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x91749783918374b29362b432927142517421432174ba54ba4296978374839183b563b263b3729362b43284914391927164514251a72154ba9183b563b263b3729362b43243919271a2519286a19491838673b263b37293628632763265326132 box12112_31_gram891_run0_eq (box12112_31_gram891_run32_eq)

def box12112_31_gram891 : Tree 12 := .close 48 0x91749783918374b29362b432927142517421432174ba54ba4296978374839183b563b263b3729362b43284914391927164514251a72154ba9183b563b263b3729362b43243919271a2519286a19491838673b263b37293628632763265326132
private theorem box12112_31_gram891_checked : box12112_31_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram890_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram891_run (by decide +kernel)

private def box12112_31_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram890_right.bind (run row12112Orientation.signs 22 0xb263b3724210b263b3724031b263b37243919183b263b37293629062806292868673b2637063863276326032))).map Grid.toRows)
private def box12112_31_gram892_run0 : Option (Grid 12) := box12112_31_gram892_run0Rows.map Grid.ofRows
private theorem box12112_31_gram892_run0_eq : (box12112_31_gram890_right.bind (run row12112Orientation.signs 22 0xb263b3724210b263b3724031b263b37243919183b263b37293629062806292868673b2637063863276326032)) = box12112_31_gram892_run0 := by decide +kernel

private theorem box12112_31_gram892_run : box12112_31_gram890_right.bind (run row12112Orientation.signs 22 0xb263b3724210b263b3724031b263b37243919183b263b37293629062806292868673b2637063863276326032) = box12112_31_gram892_run0 :=
  box12112_31_gram892_run0_eq

private def box12112_31_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram892_run0 0 0 2 8 (-152290728174705) false).map Grid.toRows)
private def box12112_31_gram892_left : Option (Grid 12) := box12112_31_gram892_leftRows.map Grid.ofRows
private theorem box12112_31_gram892_left_eq : splitChild? row12112Orientation.signs box12112_31_gram892_run0 0 0 2 8 (-152290728174705) false = box12112_31_gram892_left := by decide +kernel

private def box12112_31_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram892_run0 0 0 2 8 (-152290728174705) true).map Grid.toRows)
private def box12112_31_gram892_right : Option (Grid 12) := box12112_31_gram892_rightRows.map Grid.ofRows
private theorem box12112_31_gram892_right_eq : splitChild? row12112Orientation.signs box12112_31_gram892_run0 0 0 2 8 (-152290728174705) true = box12112_31_gram892_right := by decide +kernel

private def box12112_31_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram892_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram893_run0 : Option (Grid 12) := box12112_31_gram893_run0Rows.map Grid.ofRows
private theorem box12112_31_gram893_run0_eq : (box12112_31_gram892_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram893_run0 := by decide +kernel

private theorem box12112_31_gram893_run : box12112_31_gram892_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram893_run0 :=
  box12112_31_gram893_run0_eq

def box12112_31_gram893 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram893_checked : box12112_31_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram892_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram893_run (by decide +kernel)

private def box12112_31_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram892_right.bind (run row12112Orientation.signs 32 0x514343b2b372b342b43242b1b45143514251b521532154ba51bab1a4a194b563b263b372a152b432b1324391a980a2b8a0b8a8b59183b563b263b063b872b37281729362653271325132927190719286728591837183b26342535382b082b372815286328132))).map Grid.toRows)
private def box12112_31_gram894_run0 : Option (Grid 12) := box12112_31_gram894_run0Rows.map Grid.ofRows
private theorem box12112_31_gram894_run0_eq : (box12112_31_gram892_right.bind (run row12112Orientation.signs 32 0x514343b2b372b342b43242b1b45143514251b521532154ba51bab1a4a194b563b263b372a152b432b1324391a980a2b8a0b8a8b59183b563b263b063b872b37281729362653271325132927190719286728591837183b26342535382b082b372815286328132)) = box12112_31_gram894_run0 := by decide +kernel

private def box12112_31_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram894_run0.bind (run row12112Orientation.signs 19 0x514343b2b372b342b43242b1b45143514251b521532154ba51bab1a4a194b563b263b372a152))).map Grid.toRows)
private def box12112_31_gram894_run32 : Option (Grid 12) := box12112_31_gram894_run32Rows.map Grid.ofRows
private theorem box12112_31_gram894_run32_eq : (box12112_31_gram894_run0.bind (run row12112Orientation.signs 19 0x514343b2b372b342b43242b1b45143514251b521532154ba51bab1a4a194b563b263b372a152)) = box12112_31_gram894_run32 := by decide +kernel

private theorem box12112_31_gram894_run : box12112_31_gram892_right.bind (run row12112Orientation.signs 51 0x514343b2b372b342b43242b1b45143514251b521532154ba51bab1a4a194b563b263b372a152b432b1324391a980a2b8a0b8a8b59183b563b263b063b872b37281729362653271325132927190719286728591837183b26342535382b082b372815286328132) = box12112_31_gram894_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x514343b2b372b342b43242b1b45143514251b521532154ba51bab1a4a194b563b263b372a152b432b1324391a980a2b8a0b8a8b59183b563b263b063b872b37281729362653271325132927190719286728591837183b26342535382b082b372815286328132 box12112_31_gram894_run0_eq (box12112_31_gram894_run32_eq)

def box12112_31_gram894 : Tree 12 := .close 51 0x514343b2b372b342b43242b1b45143514251b521532154ba51bab1a4a194b563b263b372a152b432b1324391a980a2b8a0b8a8b59183b563b263b063b872b37281729362653271325132927190719286728591837183b26342535382b082b372815286328132
private theorem box12112_31_gram894_checked : box12112_31_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram892_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram894_run (by decide +kernel)

def box12112_31_gram892 : Tree 12 := .split 22 0xb263b3724210b263b3724031b263b37243919183b263b37293629062806292868673b2637063863276326032 2 8 (-152290728174705) box12112_31_gram893 box12112_31_gram894
private theorem box12112_31_gram892_checked : box12112_31_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram890_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram892_run box12112_31_gram892_left_eq box12112_31_gram892_right_eq box12112_31_gram893_checked box12112_31_gram894_checked

def box12112_31_gram890 : Tree 12 := .split 38 0xb263b372b263b3724210b263b3724031b263b3724391b26372859183b37293628132513292717521728591837183b873b26342535382b37293629271823175217283815281325132a0212130 3 6 (57385793225457) box12112_31_gram891 box12112_31_gram892
private theorem box12112_31_gram890_checked : box12112_31_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram889_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram890_run box12112_31_gram890_left_eq box12112_31_gram890_right_eq box12112_31_gram891_checked box12112_31_gram892_checked

private def box12112_31_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram889_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram895_run0 : Option (Grid 12) := box12112_31_gram895_run0Rows.map Grid.ofRows
private theorem box12112_31_gram895_run0_eq : (box12112_31_gram889_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram895_run0 := by decide +kernel

private theorem box12112_31_gram895_run : box12112_31_gram889_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram895_run0 :=
  box12112_31_gram895_run0_eq

def box12112_31_gram895 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram895_checked : box12112_31_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram889_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram895_run (by decide +kernel)

def box12112_31_gram889 : Tree 12 := .split 0 0x0 2 3 (65859129172348) box12112_31_gram890 box12112_31_gram895
private theorem box12112_31_gram889_checked : box12112_31_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram888_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram889_run box12112_31_gram889_left_eq box12112_31_gram889_right_eq box12112_31_gram890_checked box12112_31_gram895_checked

private theorem box12112_31_gram896_run : box12112_31_gram888_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram888_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram888_right

private def box12112_31_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram888_right 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram896_left : Option (Grid 12) := box12112_31_gram896_leftRows.map Grid.ofRows
private theorem box12112_31_gram896_left_eq : splitChild? row12112Orientation.signs box12112_31_gram888_right 0 0 2 3 (65859129172348) false = box12112_31_gram896_left := by decide +kernel

private def box12112_31_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram888_right 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram896_right : Option (Grid 12) := box12112_31_gram896_rightRows.map Grid.ofRows
private theorem box12112_31_gram896_right_eq : splitChild? row12112Orientation.signs box12112_31_gram888_right 0 0 2 3 (65859129172348) true = box12112_31_gram896_right := by decide +kernel

private def box12112_31_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram896_left.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_31_gram897_run0 : Option (Grid 12) := box12112_31_gram897_run0Rows.map Grid.ofRows
private theorem box12112_31_gram897_run0_eq : (box12112_31_gram896_left.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_31_gram897_run0 := by decide +kernel

private theorem box12112_31_gram897_run : box12112_31_gram896_left.bind (run row12112Orientation.signs 2 0x51322130) = box12112_31_gram897_run0 :=
  box12112_31_gram897_run0_eq

private def box12112_31_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram897_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram897_left : Option (Grid 12) := box12112_31_gram897_leftRows.map Grid.ofRows
private theorem box12112_31_gram897_left_eq : splitChild? row12112Orientation.signs box12112_31_gram897_run0 0 0 3 6 (57385793225457) false = box12112_31_gram897_left := by decide +kernel

private def box12112_31_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram897_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram897_right : Option (Grid 12) := box12112_31_gram897_rightRows.map Grid.ofRows
private theorem box12112_31_gram897_right_eq : splitChild? row12112Orientation.signs box12112_31_gram897_run0 0 0 3 6 (57385793225457) true = box12112_31_gram897_right := by decide +kernel

private def box12112_31_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram897_left.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_31_gram898_run0 : Option (Grid 12) := box12112_31_gram898_run0Rows.map Grid.ofRows
private theorem box12112_31_gram898_run0_eq : (box12112_31_gram897_left.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_31_gram898_run0 := by decide +kernel

private theorem box12112_31_gram898_run : box12112_31_gram897_left.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_31_gram898_run0 :=
  box12112_31_gram898_run0_eq

private def box12112_31_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram898_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram898_left : Option (Grid 12) := box12112_31_gram898_leftRows.map Grid.ofRows
private theorem box12112_31_gram898_left_eq : splitChild? row12112Orientation.signs box12112_31_gram898_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram898_left := by decide +kernel

private def box12112_31_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram898_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram898_right : Option (Grid 12) := box12112_31_gram898_rightRows.map Grid.ofRows
private theorem box12112_31_gram898_right_eq : splitChild? row12112Orientation.signs box12112_31_gram898_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram898_right := by decide +kernel

private def box12112_31_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram898_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372713272859183b263b372936292717521728572837183b26381528132))).map Grid.toRows)
private def box12112_31_gram899_run0 : Option (Grid 12) := box12112_31_gram899_run0Rows.map Grid.ofRows
private theorem box12112_31_gram899_run0_eq : (box12112_31_gram898_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372713272859183b263b372936292717521728572837183b26381528132)) = box12112_31_gram899_run0 := by decide +kernel

private theorem box12112_31_gram899_run : box12112_31_gram898_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372713272859183b263b372936292717521728572837183b26381528132) = box12112_31_gram899_run0 :=
  box12112_31_gram899_run0_eq

private def box12112_31_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram899_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram899_left : Option (Grid 12) := box12112_31_gram899_leftRows.map Grid.ofRows
private theorem box12112_31_gram899_left_eq : splitChild? row12112Orientation.signs box12112_31_gram899_run0 0 0 2 3 (59953624998288) false = box12112_31_gram899_left := by decide +kernel

private def box12112_31_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram899_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram899_right : Option (Grid 12) := box12112_31_gram899_rightRows.map Grid.ofRows
private theorem box12112_31_gram899_right_eq : splitChild? row12112Orientation.signs box12112_31_gram899_run0 0 0 2 3 (59953624998288) true = box12112_31_gram899_right := by decide +kernel

private def box12112_31_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram899_left.bind (run row12112Orientation.signs 9 0xb372b1324210b263b372b263813251322130))).map Grid.toRows)
private def box12112_31_gram900_run0 : Option (Grid 12) := box12112_31_gram900_run0Rows.map Grid.ofRows
private theorem box12112_31_gram900_run0_eq : (box12112_31_gram899_left.bind (run row12112Orientation.signs 9 0xb372b1324210b263b372b263813251322130)) = box12112_31_gram900_run0 := by decide +kernel

private theorem box12112_31_gram900_run : box12112_31_gram899_left.bind (run row12112Orientation.signs 9 0xb372b1324210b263b372b263813251322130) = box12112_31_gram900_run0 :=
  box12112_31_gram900_run0_eq

private def box12112_31_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram900_run0 0 0 3 6 (51527598439919) false).map Grid.toRows)
private def box12112_31_gram900_left : Option (Grid 12) := box12112_31_gram900_leftRows.map Grid.ofRows
private theorem box12112_31_gram900_left_eq : splitChild? row12112Orientation.signs box12112_31_gram900_run0 0 0 3 6 (51527598439919) false = box12112_31_gram900_left := by decide +kernel

private def box12112_31_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram900_run0 0 0 3 6 (51527598439919) true).map Grid.toRows)
private def box12112_31_gram900_right : Option (Grid 12) := box12112_31_gram900_rightRows.map Grid.ofRows
private theorem box12112_31_gram900_right_eq : splitChild? row12112Orientation.signs box12112_31_gram900_run0 0 0 3 6 (51527598439919) true = box12112_31_gram900_right := by decide +kernel

private def box12112_31_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram900_left.bind (run row12112Orientation.signs 17 0x51bab1a5a1949183b5639362a152a2b19271b321b1a5a1949183b563b26393626532))).map Grid.toRows)
private def box12112_31_gram901_run0 : Option (Grid 12) := box12112_31_gram901_run0Rows.map Grid.ofRows
private theorem box12112_31_gram901_run0_eq : (box12112_31_gram900_left.bind (run row12112Orientation.signs 17 0x51bab1a5a1949183b5639362a152a2b19271b321b1a5a1949183b563b26393626532)) = box12112_31_gram901_run0 := by decide +kernel

private theorem box12112_31_gram901_run : box12112_31_gram900_left.bind (run row12112Orientation.signs 17 0x51bab1a5a1949183b5639362a152a2b19271b321b1a5a1949183b563b26393626532) = box12112_31_gram901_run0 :=
  box12112_31_gram901_run0_eq

def box12112_31_gram901 : Tree 12 := .close 17 0x51bab1a5a1949183b5639362a152a2b19271b321b1a5a1949183b563b26393626532
private theorem box12112_31_gram901_checked : box12112_31_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram900_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram901_run (by decide +kernel)

private def box12112_31_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram900_right.bind (run row12112Orientation.signs 27 0x42b342a342934263b372a352b432a2b16451a2515321432151baa3b6549642a5a152a2b154619261b1a5a194b563b263916265326132))).map Grid.toRows)
private def box12112_31_gram902_run0 : Option (Grid 12) := box12112_31_gram902_run0Rows.map Grid.ofRows
private theorem box12112_31_gram902_run0_eq : (box12112_31_gram900_right.bind (run row12112Orientation.signs 27 0x42b342a342934263b372a352b432a2b16451a2515321432151baa3b6549642a5a152a2b154619261b1a5a194b563b263916265326132)) = box12112_31_gram902_run0 := by decide +kernel

private theorem box12112_31_gram902_run : box12112_31_gram900_right.bind (run row12112Orientation.signs 27 0x42b342a342934263b372a352b432a2b16451a2515321432151baa3b6549642a5a152a2b154619261b1a5a194b563b263916265326132) = box12112_31_gram902_run0 :=
  box12112_31_gram902_run0_eq

def box12112_31_gram902 : Tree 12 := .close 27 0x42b342a342934263b372a352b432a2b16451a2515321432151baa3b6549642a5a152a2b154619261b1a5a194b563b263916265326132
private theorem box12112_31_gram902_checked : box12112_31_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram900_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram902_run (by decide +kernel)

def box12112_31_gram900 : Tree 12 := .split 9 0xb372b1324210b263b372b263813251322130 3 6 (51527598439919) box12112_31_gram901 box12112_31_gram902
private theorem box12112_31_gram900_checked : box12112_31_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram899_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram900_run box12112_31_gram900_left_eq box12112_31_gram900_right_eq box12112_31_gram901_checked box12112_31_gram902_checked

private def box12112_31_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram899_right.bind (run row12112Orientation.signs 32 0x543254b142b15461b4514251b52154ba51bab1a4a194b563a982b372a1526532b432b1325132a2b143919271a2514210b1a5a1949783728391837183b563b26342535382b37293626532b13281326132513292712130))).map Grid.toRows)
private def box12112_31_gram903_run0 : Option (Grid 12) := box12112_31_gram903_run0Rows.map Grid.ofRows
private theorem box12112_31_gram903_run0_eq : (box12112_31_gram899_right.bind (run row12112Orientation.signs 32 0x543254b142b15461b4514251b52154ba51bab1a4a194b563a982b372a1526532b432b1325132a2b143919271a2514210b1a5a1949783728391837183b563b26342535382b37293626532b13281326132513292712130)) = box12112_31_gram903_run0 := by decide +kernel

private def box12112_31_gram903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram903_run0.bind (run row12112Orientation.signs 11 0x543254b142b15461b4514251b52154ba51bab1a4a194))).map Grid.toRows)
private def box12112_31_gram903_run32 : Option (Grid 12) := box12112_31_gram903_run32Rows.map Grid.ofRows
private theorem box12112_31_gram903_run32_eq : (box12112_31_gram903_run0.bind (run row12112Orientation.signs 11 0x543254b142b15461b4514251b52154ba51bab1a4a194)) = box12112_31_gram903_run32 := by decide +kernel

private theorem box12112_31_gram903_run : box12112_31_gram899_right.bind (run row12112Orientation.signs 43 0x543254b142b15461b4514251b52154ba51bab1a4a194b563a982b372a1526532b432b1325132a2b143919271a2514210b1a5a1949783728391837183b563b26342535382b37293626532b13281326132513292712130) = box12112_31_gram903_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x543254b142b15461b4514251b52154ba51bab1a4a194b563a982b372a1526532b432b1325132a2b143919271a2514210b1a5a1949783728391837183b563b26342535382b37293626532b13281326132513292712130 box12112_31_gram903_run0_eq (box12112_31_gram903_run32_eq)

def box12112_31_gram903 : Tree 12 := .close 43 0x543254b142b15461b4514251b52154ba51bab1a4a194b563a982b372a1526532b432b1325132a2b143919271a2514210b1a5a1949783728391837183b563b26342535382b37293626532b13281326132513292712130
private theorem box12112_31_gram903_checked : box12112_31_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram899_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram903_run (by decide +kernel)

def box12112_31_gram899 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372713272859183b263b372936292717521728572837183b26381528132 2 3 (59953624998288) box12112_31_gram900 box12112_31_gram903
private theorem box12112_31_gram899_checked : box12112_31_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram898_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram899_run box12112_31_gram899_left_eq box12112_31_gram899_right_eq box12112_31_gram900_checked box12112_31_gram903_checked

private def box12112_31_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram898_right.bind (run row12112Orientation.signs 12 0xb372b263b372b263b372b263b3727283b263728553828652))).map Grid.toRows)
private def box12112_31_gram904_run0 : Option (Grid 12) := box12112_31_gram904_run0Rows.map Grid.ofRows
private theorem box12112_31_gram904_run0_eq : (box12112_31_gram898_right.bind (run row12112Orientation.signs 12 0xb372b263b372b263b372b263b3727283b263728553828652)) = box12112_31_gram904_run0 := by decide +kernel

private theorem box12112_31_gram904_run : box12112_31_gram898_right.bind (run row12112Orientation.signs 12 0xb372b263b372b263b372b263b3727283b263728553828652) = box12112_31_gram904_run0 :=
  box12112_31_gram904_run0_eq

private def box12112_31_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram904_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram904_left : Option (Grid 12) := box12112_31_gram904_leftRows.map Grid.ofRows
private theorem box12112_31_gram904_left_eq : splitChild? row12112Orientation.signs box12112_31_gram904_run0 0 0 2 3 (59953624998288) false = box12112_31_gram904_left := by decide +kernel

private def box12112_31_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram904_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram904_right : Option (Grid 12) := box12112_31_gram904_rightRows.map Grid.ofRows
private theorem box12112_31_gram904_right_eq : splitChild? row12112Orientation.signs box12112_31_gram904_run0 0 0 2 3 (59953624998288) true = box12112_31_gram904_right := by decide +kernel

private def box12112_31_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram904_left.bind (run row12112Orientation.signs 25 0xb1a4b4a2b172a1527132a2b142b1425154969586b1a5a1947283b563b2635382b372916286326532b1326132513292712130))).map Grid.toRows)
private def box12112_31_gram905_run0 : Option (Grid 12) := box12112_31_gram905_run0Rows.map Grid.ofRows
private theorem box12112_31_gram905_run0_eq : (box12112_31_gram904_left.bind (run row12112Orientation.signs 25 0xb1a4b4a2b172a1527132a2b142b1425154969586b1a5a1947283b563b2635382b372916286326532b1326132513292712130)) = box12112_31_gram905_run0 := by decide +kernel

private theorem box12112_31_gram905_run : box12112_31_gram904_left.bind (run row12112Orientation.signs 25 0xb1a4b4a2b172a1527132a2b142b1425154969586b1a5a1947283b563b2635382b372916286326532b1326132513292712130) = box12112_31_gram905_run0 :=
  box12112_31_gram905_run0_eq

def box12112_31_gram905 : Tree 12 := .close 25 0xb1a4b4a2b172a1527132a2b142b1425154969586b1a5a1947283b563b2635382b372916286326532b1326132513292712130
private theorem box12112_31_gram905_checked : box12112_31_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram904_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram905_run (by decide +kernel)

private def box12112_31_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram904_right.bind (run row12112Orientation.signs 24 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372a1525132a2b1a1947283538291626532b132613292712130))).map Grid.toRows)
private def box12112_31_gram906_run0 : Option (Grid 12) := box12112_31_gram906_run0Rows.map Grid.ofRows
private theorem box12112_31_gram906_run0_eq : (box12112_31_gram904_right.bind (run row12112Orientation.signs 24 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372a1525132a2b1a1947283538291626532b132613292712130)) = box12112_31_gram906_run0 := by decide +kernel

private theorem box12112_31_gram906_run : box12112_31_gram904_right.bind (run row12112Orientation.signs 24 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372a1525132a2b1a1947283538291626532b132613292712130) = box12112_31_gram906_run0 :=
  box12112_31_gram906_run0_eq

def box12112_31_gram906 : Tree 12 := .close 24 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372a1525132a2b1a1947283538291626532b132613292712130
private theorem box12112_31_gram906_checked : box12112_31_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram904_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram906_run (by decide +kernel)

def box12112_31_gram904 : Tree 12 := .split 12 0xb372b263b372b263b372b263b3727283b263728553828652 2 3 (59953624998288) box12112_31_gram905 box12112_31_gram906
private theorem box12112_31_gram904_checked : box12112_31_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram898_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram904_run box12112_31_gram904_left_eq box12112_31_gram904_right_eq box12112_31_gram905_checked box12112_31_gram906_checked

def box12112_31_gram898 : Tree 12 := .split 3 0x756376836532 2 8 (-131267027983806) box12112_31_gram899 box12112_31_gram904
private theorem box12112_31_gram898_checked : box12112_31_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram897_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram898_run box12112_31_gram898_left_eq box12112_31_gram898_right_eq box12112_31_gram899_checked box12112_31_gram904_checked

private def box12112_31_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram897_right.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_31_gram907_run0 : Option (Grid 12) := box12112_31_gram907_run0Rows.map Grid.ofRows
private theorem box12112_31_gram907_run0_eq : (box12112_31_gram897_right.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_31_gram907_run0 := by decide +kernel

private theorem box12112_31_gram907_run : box12112_31_gram897_right.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_31_gram907_run0 :=
  box12112_31_gram907_run0_eq

private def box12112_31_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram907_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram907_left : Option (Grid 12) := box12112_31_gram907_leftRows.map Grid.ofRows
private theorem box12112_31_gram907_left_eq : splitChild? row12112Orientation.signs box12112_31_gram907_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram907_left := by decide +kernel

private def box12112_31_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram907_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram907_right : Option (Grid 12) := box12112_31_gram907_rightRows.map Grid.ofRows
private theorem box12112_31_gram907_right_eq : splitChild? row12112Orientation.signs box12112_31_gram907_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram907_right := by decide +kernel

private def box12112_31_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram907_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b3727521728572837183b26381528132))).map Grid.toRows)
private def box12112_31_gram908_run0 : Option (Grid 12) := box12112_31_gram908_run0Rows.map Grid.ofRows
private theorem box12112_31_gram908_run0_eq : (box12112_31_gram907_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b3727521728572837183b26381528132)) = box12112_31_gram908_run0 := by decide +kernel

private theorem box12112_31_gram908_run : box12112_31_gram907_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b3727521728572837183b26381528132) = box12112_31_gram908_run0 :=
  box12112_31_gram908_run0_eq

private def box12112_31_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram908_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram908_left : Option (Grid 12) := box12112_31_gram908_leftRows.map Grid.ofRows
private theorem box12112_31_gram908_left_eq : splitChild? row12112Orientation.signs box12112_31_gram908_run0 0 0 2 3 (59953624998288) false = box12112_31_gram908_left := by decide +kernel

private def box12112_31_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram908_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram908_right : Option (Grid 12) := box12112_31_gram908_rightRows.map Grid.ofRows
private theorem box12112_31_gram908_right_eq : splitChild? row12112Orientation.signs box12112_31_gram908_run0 0 0 2 3 (59953624998288) true = box12112_31_gram908_right := by decide +kernel

private def box12112_31_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram908_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b56381526532b132b521532151bab1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b1327132a1947283b263b372916265326132513292712130))).map Grid.toRows)
private def box12112_31_gram909_run0 : Option (Grid 12) := box12112_31_gram909_run0Rows.map Grid.ofRows
private theorem box12112_31_gram909_run0_eq : (box12112_31_gram908_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b56381526532b132b521532151bab1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b1327132a1947283b263b372916265326132513292712130)) = box12112_31_gram909_run0 := by decide +kernel

private def box12112_31_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram909_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949183))).map Grid.toRows)
private def box12112_31_gram909_run32 : Option (Grid 12) := box12112_31_gram909_run32Rows.map Grid.ofRows
private theorem box12112_31_gram909_run32_eq : (box12112_31_gram909_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949183)) = box12112_31_gram909_run32 := by decide +kernel

private theorem box12112_31_gram909_run : box12112_31_gram908_left.bind (run row12112Orientation.signs 35 0xb1a5a1949183b56381526532b132b521532151bab1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b1327132a1947283b263b372916265326132513292712130) = box12112_31_gram909_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a1949183b56381526532b132b521532151bab1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b1327132a1947283b263b372916265326132513292712130 box12112_31_gram909_run0_eq (box12112_31_gram909_run32_eq)

def box12112_31_gram909 : Tree 12 := .close 35 0xb1a5a1949183b56381526532b132b521532151bab1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b1327132a1947283b263b372916265326132513292712130
private theorem box12112_31_gram909_checked : box12112_31_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram908_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram909_run (by decide +kernel)

private def box12112_31_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram908_right.bind (run row12112Orientation.signs 32 0x42b34263436164514321421054ba4296b43264514031432154ba4296b43264816451425154bab563b263b4324210b372439140318673b263b37293627632653251324391927172837183b26342535382b37293629162815281326132513292712130))).map Grid.toRows)
private def box12112_31_gram910_run0 : Option (Grid 12) := box12112_31_gram910_run0Rows.map Grid.ofRows
private theorem box12112_31_gram910_run0_eq : (box12112_31_gram908_right.bind (run row12112Orientation.signs 32 0x42b34263436164514321421054ba4296b43264514031432154ba4296b43264816451425154bab563b263b4324210b372439140318673b263b37293627632653251324391927172837183b26342535382b37293629162815281326132513292712130)) = box12112_31_gram910_run0 := by decide +kernel

private def box12112_31_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram910_run0.bind (run row12112Orientation.signs 17 0x42b34263436164514321421054ba4296b43264514031432154ba4296b43264816451))).map Grid.toRows)
private def box12112_31_gram910_run32 : Option (Grid 12) := box12112_31_gram910_run32Rows.map Grid.ofRows
private theorem box12112_31_gram910_run32_eq : (box12112_31_gram910_run0.bind (run row12112Orientation.signs 17 0x42b34263436164514321421054ba4296b43264514031432154ba4296b43264816451)) = box12112_31_gram910_run32 := by decide +kernel

private theorem box12112_31_gram910_run : box12112_31_gram908_right.bind (run row12112Orientation.signs 49 0x42b34263436164514321421054ba4296b43264514031432154ba4296b43264816451425154bab563b263b4324210b372439140318673b263b37293627632653251324391927172837183b26342535382b37293629162815281326132513292712130) = box12112_31_gram910_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x42b34263436164514321421054ba4296b43264514031432154ba4296b43264816451425154bab563b263b4324210b372439140318673b263b37293627632653251324391927172837183b26342535382b37293629162815281326132513292712130 box12112_31_gram910_run0_eq (box12112_31_gram910_run32_eq)

def box12112_31_gram910 : Tree 12 := .close 49 0x42b34263436164514321421054ba4296b43264514031432154ba4296b43264816451425154bab563b263b4324210b372439140318673b263b37293627632653251324391927172837183b26342535382b37293629162815281326132513292712130
private theorem box12112_31_gram910_checked : box12112_31_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram908_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram910_run (by decide +kernel)

def box12112_31_gram908 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b3727285b263b3727521728572837183b26381528132 2 3 (59953624998288) box12112_31_gram909 box12112_31_gram910
private theorem box12112_31_gram908_checked : box12112_31_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram907_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram908_run box12112_31_gram908_left_eq box12112_31_gram908_right_eq box12112_31_gram909_checked box12112_31_gram910_checked

private def box12112_31_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram907_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b3727283b263b3727285b2635382))).map Grid.toRows)
private def box12112_31_gram911_run0 : Option (Grid 12) := box12112_31_gram911_run0Rows.map Grid.ofRows
private theorem box12112_31_gram911_run0_eq : (box12112_31_gram907_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b3727283b263b3727285b2635382)) = box12112_31_gram911_run0 := by decide +kernel

private theorem box12112_31_gram911_run : box12112_31_gram907_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b3727283b263b3727285b2635382) = box12112_31_gram911_run0 :=
  box12112_31_gram911_run0_eq

private def box12112_31_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram911_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram911_left : Option (Grid 12) := box12112_31_gram911_leftRows.map Grid.ofRows
private theorem box12112_31_gram911_left_eq : splitChild? row12112Orientation.signs box12112_31_gram911_run0 0 0 2 3 (59953624998288) false = box12112_31_gram911_left := by decide +kernel

private def box12112_31_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram911_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram911_right : Option (Grid 12) := box12112_31_gram911_rightRows.map Grid.ofRows
private theorem box12112_31_gram911_right_eq : splitChild? row12112Orientation.signs box12112_31_gram911_run0 0 0 2 3 (59953624998288) true = box12112_31_gram911_right := by decide +kernel

private def box12112_31_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram911_left.bind (run row12112Orientation.signs 14 0x532151bab1a5a194b5635382b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_31_gram912_run0 : Option (Grid 12) := box12112_31_gram912_run0Rows.map Grid.ofRows
private theorem box12112_31_gram912_run0_eq : (box12112_31_gram911_left.bind (run row12112Orientation.signs 14 0x532151bab1a5a194b5635382b37291626532b1326132513292712130)) = box12112_31_gram912_run0 := by decide +kernel

private theorem box12112_31_gram912_run : box12112_31_gram911_left.bind (run row12112Orientation.signs 14 0x532151bab1a5a194b5635382b37291626532b1326132513292712130) = box12112_31_gram912_run0 :=
  box12112_31_gram912_run0_eq

def box12112_31_gram912 : Tree 12 := .close 14 0x532151bab1a5a194b5635382b37291626532b1326132513292712130
private theorem box12112_31_gram912_checked : box12112_31_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram911_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram912_run (by decide +kernel)

private def box12112_31_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram911_right.bind (run row12112Orientation.signs 28 0x51bab1a4b563b372a1526532b432b1325132a2b143914210b1a5a1947283b563b2634253538293629162b5326532b1326132513292712130))).map Grid.toRows)
private def box12112_31_gram913_run0 : Option (Grid 12) := box12112_31_gram913_run0Rows.map Grid.ofRows
private theorem box12112_31_gram913_run0_eq : (box12112_31_gram911_right.bind (run row12112Orientation.signs 28 0x51bab1a4b563b372a1526532b432b1325132a2b143914210b1a5a1947283b563b2634253538293629162b5326532b1326132513292712130)) = box12112_31_gram913_run0 := by decide +kernel

private theorem box12112_31_gram913_run : box12112_31_gram911_right.bind (run row12112Orientation.signs 28 0x51bab1a4b563b372a1526532b432b1325132a2b143914210b1a5a1947283b563b2634253538293629162b5326532b1326132513292712130) = box12112_31_gram913_run0 :=
  box12112_31_gram913_run0_eq

def box12112_31_gram913 : Tree 12 := .close 28 0x51bab1a4b563b372a1526532b432b1325132a2b143914210b1a5a1947283b563b2634253538293629162b5326532b1326132513292712130
private theorem box12112_31_gram913_checked : box12112_31_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram911_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram913_run (by decide +kernel)

def box12112_31_gram911 : Tree 12 := .split 13 0xb372b263b372b263b372b263b3727283b263b3727285b2635382 2 3 (59953624998288) box12112_31_gram912 box12112_31_gram913
private theorem box12112_31_gram911_checked : box12112_31_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram907_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram911_run box12112_31_gram911_left_eq box12112_31_gram911_right_eq box12112_31_gram912_checked box12112_31_gram913_checked

def box12112_31_gram907 : Tree 12 := .split 3 0x756376836532 2 8 (-131267027983806) box12112_31_gram908 box12112_31_gram911
private theorem box12112_31_gram907_checked : box12112_31_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram897_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram907_run box12112_31_gram907_left_eq box12112_31_gram907_right_eq box12112_31_gram908_checked box12112_31_gram911_checked

def box12112_31_gram897 : Tree 12 := .split 2 0x51322130 3 6 (57385793225457) box12112_31_gram898 box12112_31_gram907
private theorem box12112_31_gram897_checked : box12112_31_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram896_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram897_run box12112_31_gram897_left_eq box12112_31_gram897_right_eq box12112_31_gram898_checked box12112_31_gram907_checked

private def box12112_31_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram896_right.bind (run row12112Orientation.signs 8 0x75217285752172834253b16251322130))).map Grid.toRows)
private def box12112_31_gram914_run0 : Option (Grid 12) := box12112_31_gram914_run0Rows.map Grid.ofRows
private theorem box12112_31_gram914_run0_eq : (box12112_31_gram896_right.bind (run row12112Orientation.signs 8 0x75217285752172834253b16251322130)) = box12112_31_gram914_run0 := by decide +kernel

private theorem box12112_31_gram914_run : box12112_31_gram896_right.bind (run row12112Orientation.signs 8 0x75217285752172834253b16251322130) = box12112_31_gram914_run0 :=
  box12112_31_gram914_run0_eq

private def box12112_31_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram914_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram914_left : Option (Grid 12) := box12112_31_gram914_leftRows.map Grid.ofRows
private theorem box12112_31_gram914_left_eq : splitChild? row12112Orientation.signs box12112_31_gram914_run0 0 0 3 6 (57385793225457) false = box12112_31_gram914_left := by decide +kernel

private def box12112_31_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram914_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram914_right : Option (Grid 12) := box12112_31_gram914_rightRows.map Grid.ofRows
private theorem box12112_31_gram914_right_eq : splitChild? row12112Orientation.signs box12112_31_gram914_run0 0 0 3 6 (57385793225457) true = box12112_31_gram914_right := by decide +kernel

private def box12112_31_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram914_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372936292718673b263763261326032))).map Grid.toRows)
private def box12112_31_gram915_run0 : Option (Grid 12) := box12112_31_gram915_run0Rows.map Grid.ofRows
private theorem box12112_31_gram915_run0_eq : (box12112_31_gram914_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372936292718673b263763261326032)) = box12112_31_gram915_run0 := by decide +kernel

private theorem box12112_31_gram915_run : box12112_31_gram914_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372936292718673b263763261326032) = box12112_31_gram915_run0 :=
  box12112_31_gram915_run0_eq

private def box12112_31_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram915_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram915_left : Option (Grid 12) := box12112_31_gram915_leftRows.map Grid.ofRows
private theorem box12112_31_gram915_left_eq : splitChild? row12112Orientation.signs box12112_31_gram915_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram915_left := by decide +kernel

private def box12112_31_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram915_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram915_right : Option (Grid 12) := box12112_31_gram915_rightRows.map Grid.ofRows
private theorem box12112_31_gram915_right_eq : splitChild? row12112Orientation.signs box12112_31_gram915_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram915_right := by decide +kernel

private def box12112_31_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram915_left.bind (run row12112Orientation.signs 31 0xb241b4214296b172b43264916430b263b37243914031432142939183b263b372936271324391927192867285728391837183b26342535382b37286328132))).map Grid.toRows)
private def box12112_31_gram916_run0 : Option (Grid 12) := box12112_31_gram916_run0Rows.map Grid.ofRows
private theorem box12112_31_gram916_run0_eq : (box12112_31_gram915_left.bind (run row12112Orientation.signs 31 0xb241b4214296b172b43264916430b263b37243914031432142939183b263b372936271324391927192867285728391837183b26342535382b37286328132)) = box12112_31_gram916_run0 := by decide +kernel

private theorem box12112_31_gram916_run : box12112_31_gram915_left.bind (run row12112Orientation.signs 31 0xb241b4214296b172b43264916430b263b37243914031432142939183b263b372936271324391927192867285728391837183b26342535382b37286328132) = box12112_31_gram916_run0 :=
  box12112_31_gram916_run0_eq

def box12112_31_gram916 : Tree 12 := .close 31 0xb241b4214296b172b43264916430b263b37243914031432142939183b263b372936271324391927192867285728391837183b26342535382b37286328132
private theorem box12112_31_gram916_checked : box12112_31_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram915_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram916_run (by decide +kernel)

private def box12112_31_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram915_right.bind (run row12112Orientation.signs 5 0xb263b3727285b263b372))).map Grid.toRows)
private def box12112_31_gram917_run0 : Option (Grid 12) := box12112_31_gram917_run0Rows.map Grid.ofRows
private theorem box12112_31_gram917_run0_eq : (box12112_31_gram915_right.bind (run row12112Orientation.signs 5 0xb263b3727285b263b372)) = box12112_31_gram917_run0 := by decide +kernel

private theorem box12112_31_gram917_run : box12112_31_gram915_right.bind (run row12112Orientation.signs 5 0xb263b3727285b263b372) = box12112_31_gram917_run0 :=
  box12112_31_gram917_run0_eq

private def box12112_31_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram917_run0 0 0 2 3 (71764633346408) false).map Grid.toRows)
private def box12112_31_gram917_left : Option (Grid 12) := box12112_31_gram917_leftRows.map Grid.ofRows
private theorem box12112_31_gram917_left_eq : splitChild? row12112Orientation.signs box12112_31_gram917_run0 0 0 2 3 (71764633346408) false = box12112_31_gram917_left := by decide +kernel

private def box12112_31_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram917_run0 0 0 2 3 (71764633346408) true).map Grid.toRows)
private def box12112_31_gram917_right : Option (Grid 12) := box12112_31_gram917_rightRows.map Grid.ofRows
private theorem box12112_31_gram917_right_eq : splitChild? row12112Orientation.signs box12112_31_gram917_run0 0 0 2 3 (71764633346408) true = box12112_31_gram917_right := by decide +kernel

private def box12112_31_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram917_left.bind (run row12112Orientation.signs 26 0xb241b4214296b1326451425154bab372b4324321b563b263b3724391421072839183b263b3729362815265328132613251322130))).map Grid.toRows)
private def box12112_31_gram918_run0 : Option (Grid 12) := box12112_31_gram918_run0Rows.map Grid.ofRows
private theorem box12112_31_gram918_run0_eq : (box12112_31_gram917_left.bind (run row12112Orientation.signs 26 0xb241b4214296b1326451425154bab372b4324321b563b263b3724391421072839183b263b3729362815265328132613251322130)) = box12112_31_gram918_run0 := by decide +kernel

private theorem box12112_31_gram918_run : box12112_31_gram917_left.bind (run row12112Orientation.signs 26 0xb241b4214296b1326451425154bab372b4324321b563b263b3724391421072839183b263b3729362815265328132613251322130) = box12112_31_gram918_run0 :=
  box12112_31_gram918_run0_eq

def box12112_31_gram918 : Tree 12 := .close 26 0xb241b4214296b1326451425154bab372b4324321b563b263b3724391421072839183b263b3729362815265328132613251322130
private theorem box12112_31_gram918_checked : box12112_31_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram917_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram918_run (by decide +kernel)

private def box12112_31_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram917_right.bind (run row12112Orientation.signs 32 0xb2414263b172b4324361645142514321421054bab563b263b372b43240314321b263b37243914210728391837183b2634253b372815265328132613251322130))).map Grid.toRows)
private def box12112_31_gram919_run0 : Option (Grid 12) := box12112_31_gram919_run0Rows.map Grid.ofRows
private theorem box12112_31_gram919_run0_eq : (box12112_31_gram917_right.bind (run row12112Orientation.signs 32 0xb2414263b172b4324361645142514321421054bab563b263b372b43240314321b263b37243914210728391837183b2634253b372815265328132613251322130)) = box12112_31_gram919_run0 := by decide +kernel

private theorem box12112_31_gram919_run : box12112_31_gram917_right.bind (run row12112Orientation.signs 32 0xb2414263b172b4324361645142514321421054bab563b263b372b43240314321b263b37243914210728391837183b2634253b372815265328132613251322130) = box12112_31_gram919_run0 :=
  box12112_31_gram919_run0_eq

def box12112_31_gram919 : Tree 12 := .close 32 0xb2414263b172b4324361645142514321421054bab563b263b372b43240314321b263b37243914210728391837183b2634253b372815265328132613251322130
private theorem box12112_31_gram919_checked : box12112_31_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram917_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram919_run (by decide +kernel)

def box12112_31_gram917 : Tree 12 := .split 5 0xb263b3727285b263b372 2 3 (71764633346408) box12112_31_gram918 box12112_31_gram919
private theorem box12112_31_gram917_checked : box12112_31_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram915_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram917_run box12112_31_gram917_left_eq box12112_31_gram917_right_eq box12112_31_gram918_checked box12112_31_gram919_checked

def box12112_31_gram915 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372936292718673b263763261326032 2 8 (-131267027983806) box12112_31_gram916 box12112_31_gram917
private theorem box12112_31_gram915_checked : box12112_31_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram914_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram915_run box12112_31_gram915_left_eq box12112_31_gram915_right_eq box12112_31_gram916_checked box12112_31_gram917_checked

private def box12112_31_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram914_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3724210b263b372b263b37293629271b2636132))).map Grid.toRows)
private def box12112_31_gram920_run0 : Option (Grid 12) := box12112_31_gram920_run0Rows.map Grid.ofRows
private theorem box12112_31_gram920_run0_eq : (box12112_31_gram914_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3724210b263b372b263b37293629271b2636132)) = box12112_31_gram920_run0 := by decide +kernel

private theorem box12112_31_gram920_run : box12112_31_gram914_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3724210b263b372b263b37293629271b2636132) = box12112_31_gram920_run0 :=
  box12112_31_gram920_run0_eq

private def box12112_31_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram920_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram920_left : Option (Grid 12) := box12112_31_gram920_leftRows.map Grid.ofRows
private theorem box12112_31_gram920_left_eq : splitChild? row12112Orientation.signs box12112_31_gram920_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram920_left := by decide +kernel

private def box12112_31_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram920_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram920_right : Option (Grid 12) := box12112_31_gram920_rightRows.map Grid.ofRows
private theorem box12112_31_gram920_right_eq : splitChild? row12112Orientation.signs box12112_31_gram920_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram920_right := by decide +kernel

private def box12112_31_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram920_left.bind (run row12112Orientation.signs 32 0x91749183817374b271b29362b142b432927142517421432154ba4296b263b372b172b432645142514321421054bab563b263b372b43274314031432192868673b263b37276326532713251324391728572839183b26342535382b37286328132))).map Grid.toRows)
private def box12112_31_gram921_run0 : Option (Grid 12) := box12112_31_gram921_run0Rows.map Grid.ofRows
private theorem box12112_31_gram921_run0_eq : (box12112_31_gram920_left.bind (run row12112Orientation.signs 32 0x91749183817374b271b29362b142b432927142517421432154ba4296b263b372b172b432645142514321421054bab563b263b372b43274314031432192868673b263b37276326532713251324391728572839183b26342535382b37286328132)) = box12112_31_gram921_run0 := by decide +kernel

private def box12112_31_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram921_run0.bind (run row12112Orientation.signs 16 0x91749183817374b271b29362b142b432927142517421432154ba4296b263b372))).map Grid.toRows)
private def box12112_31_gram921_run32 : Option (Grid 12) := box12112_31_gram921_run32Rows.map Grid.ofRows
private theorem box12112_31_gram921_run32_eq : (box12112_31_gram921_run0.bind (run row12112Orientation.signs 16 0x91749183817374b271b29362b142b432927142517421432154ba4296b263b372)) = box12112_31_gram921_run32 := by decide +kernel

private theorem box12112_31_gram921_run : box12112_31_gram920_left.bind (run row12112Orientation.signs 48 0x91749183817374b271b29362b142b432927142517421432154ba4296b263b372b172b432645142514321421054bab563b263b372b43274314031432192868673b263b37276326532713251324391728572839183b26342535382b37286328132) = box12112_31_gram921_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x91749183817374b271b29362b142b432927142517421432154ba4296b263b372b172b432645142514321421054bab563b263b372b43274314031432192868673b263b37276326532713251324391728572839183b26342535382b37286328132 box12112_31_gram921_run0_eq (box12112_31_gram921_run32_eq)

def box12112_31_gram921 : Tree 12 := .close 48 0x91749183817374b271b29362b142b432927142517421432154ba4296b263b372b172b432645142514321421054bab563b263b372b43274314031432192868673b263b37276326532713251324391728572839183b26342535382b37286328132
private theorem box12112_31_gram921_checked : box12112_31_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram920_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram921_run (by decide +kernel)

private def box12112_31_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram920_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_31_gram922_run0 : Option (Grid 12) := box12112_31_gram922_run0Rows.map Grid.ofRows
private theorem box12112_31_gram922_run0_eq : (box12112_31_gram920_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_31_gram922_run0 := by decide +kernel

private theorem box12112_31_gram922_run : box12112_31_gram920_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_31_gram922_run0 :=
  box12112_31_gram922_run0_eq

private def box12112_31_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram922_run0 0 0 2 3 (71764633346408) false).map Grid.toRows)
private def box12112_31_gram922_left : Option (Grid 12) := box12112_31_gram922_leftRows.map Grid.ofRows
private theorem box12112_31_gram922_left_eq : splitChild? row12112Orientation.signs box12112_31_gram922_run0 0 0 2 3 (71764633346408) false = box12112_31_gram922_left := by decide +kernel

private def box12112_31_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram922_run0 0 0 2 3 (71764633346408) true).map Grid.toRows)
private def box12112_31_gram922_right : Option (Grid 12) := box12112_31_gram922_rightRows.map Grid.ofRows
private theorem box12112_31_gram922_right_eq : splitChild? row12112Orientation.signs box12112_31_gram922_run0 0 0 2 3 (71764633346408) true = box12112_31_gram922_right := by decide +kernel

private def box12112_31_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram922_left.bind (run row12112Orientation.signs 22 0xb241b4214296b432b1326451425154bab563b263b372b4324321b263b3724391421091626532613251322130))).map Grid.toRows)
private def box12112_31_gram923_run0 : Option (Grid 12) := box12112_31_gram923_run0Rows.map Grid.ofRows
private theorem box12112_31_gram923_run0_eq : (box12112_31_gram922_left.bind (run row12112Orientation.signs 22 0xb241b4214296b432b1326451425154bab563b263b372b4324321b263b3724391421091626532613251322130)) = box12112_31_gram923_run0 := by decide +kernel

private theorem box12112_31_gram923_run : box12112_31_gram922_left.bind (run row12112Orientation.signs 22 0xb241b4214296b432b1326451425154bab563b263b372b4324321b263b3724391421091626532613251322130) = box12112_31_gram923_run0 :=
  box12112_31_gram923_run0_eq

def box12112_31_gram923 : Tree 12 := .close 22 0xb241b4214296b432b1326451425154bab563b263b372b4324321b263b3724391421091626532613251322130
private theorem box12112_31_gram923_checked : box12112_31_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram922_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram923_run (by decide +kernel)

private def box12112_31_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram922_right.bind (run row12112Orientation.signs 28 0xb241b4214296b1726451425154bab563b263b372b4324321b263b3724391728391837183b2634253b3729362815265328132613251322130))).map Grid.toRows)
private def box12112_31_gram924_run0 : Option (Grid 12) := box12112_31_gram924_run0Rows.map Grid.ofRows
private theorem box12112_31_gram924_run0_eq : (box12112_31_gram922_right.bind (run row12112Orientation.signs 28 0xb241b4214296b1726451425154bab563b263b372b4324321b263b3724391728391837183b2634253b3729362815265328132613251322130)) = box12112_31_gram924_run0 := by decide +kernel

private theorem box12112_31_gram924_run : box12112_31_gram922_right.bind (run row12112Orientation.signs 28 0xb241b4214296b1726451425154bab563b263b372b4324321b263b3724391728391837183b2634253b3729362815265328132613251322130) = box12112_31_gram924_run0 :=
  box12112_31_gram924_run0_eq

def box12112_31_gram924 : Tree 12 := .close 28 0xb241b4214296b1726451425154bab563b263b372b4324321b263b3724391728391837183b2634253b3729362815265328132613251322130
private theorem box12112_31_gram924_checked : box12112_31_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram922_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram924_run (by decide +kernel)

def box12112_31_gram922 : Tree 12 := .split 1 0x7285 2 3 (71764633346408) box12112_31_gram923 box12112_31_gram924
private theorem box12112_31_gram922_checked : box12112_31_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram920_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram922_run box12112_31_gram922_left_eq box12112_31_gram922_right_eq box12112_31_gram923_checked box12112_31_gram924_checked

def box12112_31_gram920 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b3724210b263b372b263b37293629271b2636132 2 8 (-131267027983806) box12112_31_gram921 box12112_31_gram922
private theorem box12112_31_gram920_checked : box12112_31_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram914_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram920_run box12112_31_gram920_left_eq box12112_31_gram920_right_eq box12112_31_gram921_checked box12112_31_gram922_checked

def box12112_31_gram914 : Tree 12 := .split 8 0x75217285752172834253b16251322130 3 6 (57385793225457) box12112_31_gram915 box12112_31_gram920
private theorem box12112_31_gram914_checked : box12112_31_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram896_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram914_run box12112_31_gram914_left_eq box12112_31_gram914_right_eq box12112_31_gram915_checked box12112_31_gram920_checked

def box12112_31_gram896 : Tree 12 := .split 0 0x0 2 3 (65859129172348) box12112_31_gram897 box12112_31_gram914
private theorem box12112_31_gram896_checked : box12112_31_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram888_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram896_run box12112_31_gram896_left_eq box12112_31_gram896_right_eq box12112_31_gram897_checked box12112_31_gram914_checked

def box12112_31_gram888 : Tree 12 := .split 4 0xb162516265326132 2 8 (-142471575078896) box12112_31_gram889 box12112_31_gram896
theorem box12112_31_gram888_checked : box12112_31_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram856_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram888_run box12112_31_gram888_left_eq box12112_31_gram888_right_eq box12112_31_gram889_checked box12112_31_gram896_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
