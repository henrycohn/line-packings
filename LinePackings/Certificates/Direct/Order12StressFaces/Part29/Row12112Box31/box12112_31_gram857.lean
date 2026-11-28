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
private def box12112_31_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram856_left.bind (run row12112Orientation.signs 5 0x86735163516265326132))).map Grid.toRows)
private def box12112_31_gram857_run0 : Option (Grid 12) := box12112_31_gram857_run0Rows.map Grid.ofRows
private theorem box12112_31_gram857_run0_eq : (box12112_31_gram856_left.bind (run row12112Orientation.signs 5 0x86735163516265326132)) = box12112_31_gram857_run0 := by decide +kernel

private theorem box12112_31_gram857_run : box12112_31_gram856_left.bind (run row12112Orientation.signs 5 0x86735163516265326132) = box12112_31_gram857_run0 :=
  box12112_31_gram857_run0_eq

private def box12112_31_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram857_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram857_left : Option (Grid 12) := box12112_31_gram857_leftRows.map Grid.ofRows
private theorem box12112_31_gram857_left_eq : splitChild? row12112Orientation.signs box12112_31_gram857_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram857_left := by decide +kernel

private def box12112_31_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram857_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram857_right : Option (Grid 12) := box12112_31_gram857_rightRows.map Grid.ofRows
private theorem box12112_31_gram857_right_eq : splitChild? row12112Orientation.signs box12112_31_gram857_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram857_right := by decide +kernel

private def box12112_31_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram857_left.bind (run row12112Orientation.signs 24 0xb3877285b873b3727521b387a1949183b873b26393629271b3877285b873b3727521b387928672837183b86386328132))).map Grid.toRows)
private def box12112_31_gram858_run0 : Option (Grid 12) := box12112_31_gram858_run0Rows.map Grid.ofRows
private theorem box12112_31_gram858_run0_eq : (box12112_31_gram857_left.bind (run row12112Orientation.signs 24 0xb3877285b873b3727521b387a1949183b873b26393629271b3877285b873b3727521b387928672837183b86386328132)) = box12112_31_gram858_run0 := by decide +kernel

private theorem box12112_31_gram858_run : box12112_31_gram857_left.bind (run row12112Orientation.signs 24 0xb3877285b873b3727521b387a1949183b873b26393629271b3877285b873b3727521b387928672837183b86386328132) = box12112_31_gram858_run0 :=
  box12112_31_gram858_run0_eq

private def box12112_31_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram858_run0 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram858_left : Option (Grid 12) := box12112_31_gram858_leftRows.map Grid.ofRows
private theorem box12112_31_gram858_left_eq : splitChild? row12112Orientation.signs box12112_31_gram858_run0 0 0 2 3 (65859129172348) false = box12112_31_gram858_left := by decide +kernel

private def box12112_31_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram858_run0 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram858_right : Option (Grid 12) := box12112_31_gram858_rightRows.map Grid.ofRows
private theorem box12112_31_gram858_right_eq : splitChild? row12112Orientation.signs box12112_31_gram858_run0 0 0 2 3 (65859129172348) true = box12112_31_gram858_right := by decide +kernel

private def box12112_31_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram858_left.bind (run row12112Orientation.signs 32 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a251823175218690648092869086728591837183b263b372936281325132703284919071823140317521869092867285918371838673b2635382b37293628052863276328132513270325032439192719071823190317521928672857283918371838673b2635382936250628152863276327532653281326132513270326032927182312130))).map Grid.toRows)
private def box12112_31_gram859_run0 : Option (Grid 12) := box12112_31_gram859_run0Rows.map Grid.ofRows
private theorem box12112_31_gram859_run0_eq : (box12112_31_gram858_left.bind (run row12112Orientation.signs 32 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a251823175218690648092869086728591837183b263b372936281325132703284919071823140317521869092867285918371838673b2635382b37293628052863276328132513270325032439192719071823190317521928672857283918371838673b2635382936250628152863276327532653281326132513270326032927182312130)) = box12112_31_gram859_run0 := by decide +kernel

private def box12112_31_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram859_run0.bind (run row12112Orientation.signs 32 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a251823175218690648092869086728591837183b263b372936281325132703284919071823140317521869092867285918371838673b2635382b37293628052863276328132))).map Grid.toRows)
private def box12112_31_gram859_run32 : Option (Grid 12) := box12112_31_gram859_run32Rows.map Grid.ofRows
private theorem box12112_31_gram859_run32_eq : (box12112_31_gram859_run0.bind (run row12112Orientation.signs 32 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a251823175218690648092869086728591837183b263b372936281325132703284919071823140317521869092867285918371838673b2635382b37293628052863276328132)) = box12112_31_gram859_run32 := by decide +kernel

private def box12112_31_gram859_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram859_run32.bind (run row12112Orientation.signs 32 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a25182317521))).map Grid.toRows)
private def box12112_31_gram859_run64 : Option (Grid 12) := box12112_31_gram859_run64Rows.map Grid.ofRows
private theorem box12112_31_gram859_run64_eq : (box12112_31_gram859_run32.bind (run row12112Orientation.signs 32 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a25182317521)) = box12112_31_gram859_run64 := by decide +kernel

private def box12112_31_gram859_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram859_run64.bind (run row12112Orientation.signs 10 0x81966194917474b2643242717421432186909780))).map Grid.toRows)
private def box12112_31_gram859_run96 : Option (Grid 12) := box12112_31_gram859_run96Rows.map Grid.ofRows
private theorem box12112_31_gram859_run96_eq : (box12112_31_gram859_run64.bind (run row12112Orientation.signs 10 0x81966194917474b2643242717421432186909780)) = box12112_31_gram859_run96 := by decide +kernel

private theorem box12112_31_gram859_run : box12112_31_gram858_left.bind (run row12112Orientation.signs 106 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a251823175218690648092869086728591837183b263b372936281325132703284919071823140317521869092867285918371838673b2635382b37293628052863276328132513270325032439192719071823190317521928672857283918371838673b2635382936250628152863276327532653281326132513270326032927182312130) = box12112_31_gram859_run96 :=
  run_from_eq row12112Orientation.signs 32 74 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a251823175218690648092869086728591837183b263b372936281325132703284919071823140317521869092867285918371838673b2635382b37293628052863276328132513270325032439192719071823190317521928672857283918371838673b2635382936250628152863276327532653281326132513270326032927182312130 box12112_31_gram859_run0_eq (run_from_eq row12112Orientation.signs 32 42 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a251823175218690648092869086728591837183b263b372936281325132703284919071823140317521869092867285918371838673b2635382b37293628052863276328132 box12112_31_gram859_run32_eq (run_from_eq row12112Orientation.signs 32 10 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a25182317521 box12112_31_gram859_run64_eq (box12112_31_gram859_run96_eq)))

def box12112_31_gram859 : Tree 12 := .close 106 0x81966194917474b2643242717421432186909780421074ba90867285b2634263b372b432703290714031a7217521432186909780421042969286908672859183b263b37293627032648192719071a251823175218690648092869086728591837183b263b372936281325132703284919071823140317521869092867285918371838673b2635382b37293628052863276328132513270325032439192719071823190317521928672857283918371838673b2635382936250628152863276327532653281326132513270326032927182312130
private theorem box12112_31_gram859_checked : box12112_31_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram858_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram859_run (by decide +kernel)

private def box12112_31_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram858_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram860_run0 : Option (Grid 12) := box12112_31_gram860_run0Rows.map Grid.ofRows
private theorem box12112_31_gram860_run0_eq : (box12112_31_gram858_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram860_run0 := by decide +kernel

private theorem box12112_31_gram860_run : box12112_31_gram858_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram860_run0 :=
  box12112_31_gram860_run0_eq

def box12112_31_gram860 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram860_checked : box12112_31_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram858_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram860_run (by decide +kernel)

def box12112_31_gram858 : Tree 12 := .split 24 0xb3877285b873b3727521b387a1949183b873b26393629271b3877285b873b3727521b387928672837183b86386328132 2 3 (65859129172348) box12112_31_gram859 box12112_31_gram860
private theorem box12112_31_gram858_checked : box12112_31_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram857_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram858_run box12112_31_gram858_left_eq box12112_31_gram858_right_eq box12112_31_gram859_checked box12112_31_gram860_checked

private theorem box12112_31_gram861_run : box12112_31_gram857_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram857_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram857_right

private def box12112_31_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram857_right 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram861_left : Option (Grid 12) := box12112_31_gram861_leftRows.map Grid.ofRows
private theorem box12112_31_gram861_left_eq : splitChild? row12112Orientation.signs box12112_31_gram857_right 0 0 2 3 (65859129172348) false = box12112_31_gram861_left := by decide +kernel

private def box12112_31_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram857_right 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram861_right : Option (Grid 12) := box12112_31_gram861_rightRows.map Grid.ofRows
private theorem box12112_31_gram861_right_eq : splitChild? row12112Orientation.signs box12112_31_gram857_right 0 0 2 3 (65859129172348) true = box12112_31_gram861_right := by decide +kernel

private def box12112_31_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram861_left.bind (run row12112Orientation.signs 9 0x72857521728575217283b162813251322130))).map Grid.toRows)
private def box12112_31_gram862_run0 : Option (Grid 12) := box12112_31_gram862_run0Rows.map Grid.ofRows
private theorem box12112_31_gram862_run0_eq : (box12112_31_gram861_left.bind (run row12112Orientation.signs 9 0x72857521728575217283b162813251322130)) = box12112_31_gram862_run0 := by decide +kernel

private theorem box12112_31_gram862_run : box12112_31_gram861_left.bind (run row12112Orientation.signs 9 0x72857521728575217283b162813251322130) = box12112_31_gram862_run0 :=
  box12112_31_gram862_run0_eq

private def box12112_31_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram862_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram862_left : Option (Grid 12) := box12112_31_gram862_leftRows.map Grid.ofRows
private theorem box12112_31_gram862_left_eq : splitChild? row12112Orientation.signs box12112_31_gram862_run0 0 0 3 6 (33953014083306) false = box12112_31_gram862_left := by decide +kernel

private def box12112_31_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram862_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram862_right : Option (Grid 12) := box12112_31_gram862_rightRows.map Grid.ofRows
private theorem box12112_31_gram862_right_eq : splitChild? row12112Orientation.signs box12112_31_gram862_run0 0 0 3 6 (33953014083306) true = box12112_31_gram862_right := by decide +kernel

private def box12112_31_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram862_left.bind (run row12112Orientation.signs 5 0x93629271918393629271))).map Grid.toRows)
private def box12112_31_gram863_run0 : Option (Grid 12) := box12112_31_gram863_run0Rows.map Grid.ofRows
private theorem box12112_31_gram863_run0_eq : (box12112_31_gram862_left.bind (run row12112Orientation.signs 5 0x93629271918393629271)) = box12112_31_gram863_run0 := by decide +kernel

private theorem box12112_31_gram863_run : box12112_31_gram862_left.bind (run row12112Orientation.signs 5 0x93629271918393629271) = box12112_31_gram863_run0 :=
  box12112_31_gram863_run0_eq

private def box12112_31_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram863_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram863_left : Option (Grid 12) := box12112_31_gram863_leftRows.map Grid.ofRows
private theorem box12112_31_gram863_left_eq : splitChild? row12112Orientation.signs box12112_31_gram863_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram863_left := by decide +kernel

private def box12112_31_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram863_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram863_right : Option (Grid 12) := box12112_31_gram863_rightRows.map Grid.ofRows
private theorem box12112_31_gram863_right_eq : splitChild? row12112Orientation.signs box12112_31_gram863_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram863_right := by decide +kernel

private def box12112_31_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram863_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285b26375217285a19472839183718381528132))).map Grid.toRows)
private def box12112_31_gram864_run0 : Option (Grid 12) := box12112_31_gram864_run0Rows.map Grid.ofRows
private theorem box12112_31_gram864_run0_eq : (box12112_31_gram863_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285b26375217285a19472839183718381528132)) = box12112_31_gram864_run0 := by decide +kernel

private theorem box12112_31_gram864_run : box12112_31_gram863_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285b26375217285a19472839183718381528132) = box12112_31_gram864_run0 :=
  box12112_31_gram864_run0_eq

private def box12112_31_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram864_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram864_left : Option (Grid 12) := box12112_31_gram864_leftRows.map Grid.ofRows
private theorem box12112_31_gram864_left_eq : splitChild? row12112Orientation.signs box12112_31_gram864_run0 0 0 2 3 (59953624998288) false = box12112_31_gram864_left := by decide +kernel

private def box12112_31_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram864_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram864_right : Option (Grid 12) := box12112_31_gram864_rightRows.map Grid.ofRows
private theorem box12112_31_gram864_right_eq : splitChild? row12112Orientation.signs box12112_31_gram864_run0 0 0 2 3 (59953624998288) true = box12112_31_gram864_right := by decide +kernel

private def box12112_31_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram864_left.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba42a5b1a4a152b432b132a2b14321b1a5b563b2634253b372b13243915461b3214210b1a59183b563b263b372b172936265326132513292712130))).map Grid.toRows)
private def box12112_31_gram865_run0 : Option (Grid 12) := box12112_31_gram865_run0Rows.map Grid.ofRows
private theorem box12112_31_gram865_run0_eq : (box12112_31_gram864_left.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba42a5b1a4a152b432b132a2b14321b1a5b563b2634253b372b13243915461b3214210b1a59183b563b263b372b172936265326132513292712130)) = box12112_31_gram865_run0 := by decide +kernel

private def box12112_31_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram865_run0.bind (run row12112Orientation.signs 2 0xb541b521))).map Grid.toRows)
private def box12112_31_gram865_run32 : Option (Grid 12) := box12112_31_gram865_run32Rows.map Grid.ofRows
private theorem box12112_31_gram865_run32_eq : (box12112_31_gram865_run0.bind (run row12112Orientation.signs 2 0xb541b521)) = box12112_31_gram865_run32 := by decide +kernel

private theorem box12112_31_gram865_run : box12112_31_gram864_left.bind (run row12112Orientation.signs 34 0xb541b521b42154ba51ba42a5b1a4a152b432b132a2b14321b1a5b563b2634253b372b13243915461b3214210b1a59183b563b263b372b172936265326132513292712130) = box12112_31_gram865_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb541b521b42154ba51ba42a5b1a4a152b432b132a2b14321b1a5b563b2634253b372b13243915461b3214210b1a59183b563b263b372b172936265326132513292712130 box12112_31_gram865_run0_eq (box12112_31_gram865_run32_eq)

def box12112_31_gram865 : Tree 12 := .close 34 0xb541b521b42154ba51ba42a5b1a4a152b432b132a2b14321b1a5b563b2634253b372b13243915461b3214210b1a59183b563b263b372b172936265326132513292712130
private theorem box12112_31_gram865_checked : box12112_31_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram864_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram865_run (by decide +kernel)

private def box12112_31_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram864_right.bind (run row12112Orientation.signs 18 0x619464916481819681939183936284919271928672839183867386327632813261322130))).map Grid.toRows)
private def box12112_31_gram866_run0 : Option (Grid 12) := box12112_31_gram866_run0Rows.map Grid.ofRows
private theorem box12112_31_gram866_run0_eq : (box12112_31_gram864_right.bind (run row12112Orientation.signs 18 0x619464916481819681939183936284919271928672839183867386327632813261322130)) = box12112_31_gram866_run0 := by decide +kernel

private theorem box12112_31_gram866_run : box12112_31_gram864_right.bind (run row12112Orientation.signs 18 0x619464916481819681939183936284919271928672839183867386327632813261322130) = box12112_31_gram866_run0 :=
  box12112_31_gram866_run0_eq

def box12112_31_gram866 : Tree 12 := .close 18 0x619464916481819681939183936284919271928672839183867386327632813261322130
private theorem box12112_31_gram866_checked : box12112_31_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram864_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram866_run (by decide +kernel)

def box12112_31_gram864 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285b26375217285a19472839183718381528132 2 3 (59953624998288) box12112_31_gram865 box12112_31_gram866
private theorem box12112_31_gram864_checked : box12112_31_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram863_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram864_run box12112_31_gram864_left_eq box12112_31_gram864_right_eq box12112_31_gram865_checked box12112_31_gram866_checked

private theorem box12112_31_gram867_run : box12112_31_gram863_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram863_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram863_right

private def box12112_31_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram863_right 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram867_left : Option (Grid 12) := box12112_31_gram867_leftRows.map Grid.ofRows
private theorem box12112_31_gram867_left_eq : splitChild? row12112Orientation.signs box12112_31_gram863_right 0 0 2 3 (59953624998288) false = box12112_31_gram867_left := by decide +kernel

private def box12112_31_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram863_right 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram867_right : Option (Grid 12) := box12112_31_gram867_rightRows.map Grid.ofRows
private theorem box12112_31_gram867_right_eq : splitChild? row12112Orientation.signs box12112_31_gram863_right 0 0 2 3 (59953624998288) true = box12112_31_gram867_right := by decide +kernel

private def box12112_31_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram867_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a19472839183b2635382936281322130))).map Grid.toRows)
private def box12112_31_gram868_run0 : Option (Grid 12) := box12112_31_gram868_run0Rows.map Grid.ofRows
private theorem box12112_31_gram868_run0_eq : (box12112_31_gram867_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a19472839183b2635382936281322130)) = box12112_31_gram868_run0 := by decide +kernel

private theorem box12112_31_gram868_run : box12112_31_gram867_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a19472839183b2635382936281322130) = box12112_31_gram868_run0 :=
  box12112_31_gram868_run0_eq

def box12112_31_gram868 : Tree 12 := .close 16 0x21b7b1a5b563b263b372653271325132a19472839183b2635382936281322130
private theorem box12112_31_gram868_checked : box12112_31_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram867_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram868_run (by decide +kernel)

private def box12112_31_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram867_right.bind (run row12112Orientation.signs 32 0xb1a5a164a6b3a653b372b1726481a321a3b76497a19486738173b563b2638453a982b372763274327132a251a341743143214285a1947283b263b372439192715461728571839362815265325132927175214210728591837183b263538293628152813261325132927175212130))).map Grid.toRows)
private def box12112_31_gram869_run0 : Option (Grid 12) := box12112_31_gram869_run0Rows.map Grid.ofRows
private theorem box12112_31_gram869_run0_eq : (box12112_31_gram867_right.bind (run row12112Orientation.signs 32 0xb1a5a164a6b3a653b372b1726481a321a3b76497a19486738173b563b2638453a982b372763274327132a251a341743143214285a1947283b263b372439192715461728571839362815265325132927175214210728591837183b263538293628152813261325132927175212130)) = box12112_31_gram869_run0 := by decide +kernel

private def box12112_31_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram869_run0.bind (run row12112Orientation.signs 23 0xb1a5a164a6b3a653b372b1726481a321a3b76497a19486738173b563b2638453a982b372763274327132a251a341))).map Grid.toRows)
private def box12112_31_gram869_run32 : Option (Grid 12) := box12112_31_gram869_run32Rows.map Grid.ofRows
private theorem box12112_31_gram869_run32_eq : (box12112_31_gram869_run0.bind (run row12112Orientation.signs 23 0xb1a5a164a6b3a653b372b1726481a321a3b76497a19486738173b563b2638453a982b372763274327132a251a341)) = box12112_31_gram869_run32 := by decide +kernel

private theorem box12112_31_gram869_run : box12112_31_gram867_right.bind (run row12112Orientation.signs 55 0xb1a5a164a6b3a653b372b1726481a321a3b76497a19486738173b563b2638453a982b372763274327132a251a341743143214285a1947283b263b372439192715461728571839362815265325132927175214210728591837183b263538293628152813261325132927175212130) = box12112_31_gram869_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb1a5a164a6b3a653b372b1726481a321a3b76497a19486738173b563b2638453a982b372763274327132a251a341743143214285a1947283b263b372439192715461728571839362815265325132927175214210728591837183b263538293628152813261325132927175212130 box12112_31_gram869_run0_eq (box12112_31_gram869_run32_eq)

def box12112_31_gram869 : Tree 12 := .close 55 0xb1a5a164a6b3a653b372b1726481a321a3b76497a19486738173b563b2638453a982b372763274327132a251a341743143214285a1947283b263b372439192715461728571839362815265325132927175214210728591837183b263538293628152813261325132927175212130
private theorem box12112_31_gram869_checked : box12112_31_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram867_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram869_run (by decide +kernel)

def box12112_31_gram867 : Tree 12 := .split 0 0x0 2 3 (59953624998288) box12112_31_gram868 box12112_31_gram869
private theorem box12112_31_gram867_checked : box12112_31_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram863_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram867_run box12112_31_gram867_left_eq box12112_31_gram867_right_eq box12112_31_gram868_checked box12112_31_gram869_checked

def box12112_31_gram863 : Tree 12 := .split 5 0x93629271918393629271 2 8 (-131267027983806) box12112_31_gram864 box12112_31_gram867
private theorem box12112_31_gram863_checked : box12112_31_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram862_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram863_run box12112_31_gram863_left_eq box12112_31_gram863_right_eq box12112_31_gram864_checked box12112_31_gram867_checked

private theorem box12112_31_gram870_run : box12112_31_gram862_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram862_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram862_right

private def box12112_31_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram862_right 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram870_left : Option (Grid 12) := box12112_31_gram870_leftRows.map Grid.ofRows
private theorem box12112_31_gram870_left_eq : splitChild? row12112Orientation.signs box12112_31_gram862_right 0 0 2 8 (-131267027983806) false = box12112_31_gram870_left := by decide +kernel

private def box12112_31_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram862_right 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram870_right : Option (Grid 12) := box12112_31_gram870_rightRows.map Grid.ofRows
private theorem box12112_31_gram870_right_eq : splitChild? row12112Orientation.signs box12112_31_gram862_right 0 0 2 8 (-131267027983806) true = box12112_31_gram870_right := by decide +kernel

private def box12112_31_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram870_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724031439193627132927172859183b26393629271752172857283718381528132))).map Grid.toRows)
private def box12112_31_gram871_run0 : Option (Grid 12) := box12112_31_gram871_run0Rows.map Grid.ofRows
private theorem box12112_31_gram871_run0_eq : (box12112_31_gram870_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724031439193627132927172859183b26393629271752172857283718381528132)) = box12112_31_gram871_run0 := by decide +kernel

private theorem box12112_31_gram871_run : box12112_31_gram870_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724031439193627132927172859183b26393629271752172857283718381528132) = box12112_31_gram871_run0 :=
  box12112_31_gram871_run0_eq

private def box12112_31_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram871_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram871_left : Option (Grid 12) := box12112_31_gram871_leftRows.map Grid.ofRows
private theorem box12112_31_gram871_left_eq : splitChild? row12112Orientation.signs box12112_31_gram871_run0 0 0 2 3 (59953624998288) false = box12112_31_gram871_left := by decide +kernel

private def box12112_31_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram871_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram871_right : Option (Grid 12) := box12112_31_gram871_rightRows.map Grid.ofRows
private theorem box12112_31_gram871_right_eq : splitChild? row12112Orientation.signs box12112_31_gram871_run0 0 0 2 3 (59953624998288) true = box12112_31_gram871_right := by decide +kernel

private def box12112_31_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram871_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563a982a152b132a2b19271a251b321b1a5a1949183b563b263b37293626532b132813251322130))).map Grid.toRows)
private def box12112_31_gram872_run0 : Option (Grid 12) := box12112_31_gram872_run0Rows.map Grid.ofRows
private theorem box12112_31_gram872_run0_eq : (box12112_31_gram871_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563a982a152b132a2b19271a251b321b1a5a1949183b563b263b37293626532b132813251322130)) = box12112_31_gram872_run0 := by decide +kernel

private theorem box12112_31_gram872_run : box12112_31_gram871_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563a982a152b132a2b19271a251b321b1a5a1949183b563b263b37293626532b132813251322130) = box12112_31_gram872_run0 :=
  box12112_31_gram872_run0_eq

def box12112_31_gram872 : Tree 12 := .close 23 0x51bab1a5a194b563a982a152b132a2b19271a251b321b1a5a1949183b563b263b37293626532b132813251322130
private theorem box12112_31_gram872_checked : box12112_31_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram871_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram872_run (by decide +kernel)

private def box12112_31_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram871_right.bind (run row12112Orientation.signs 32 0x21b4b1a4a19442b3b4634263b372a142b432b13242b16491436164514351425154ba9183b563b263b37293626532b432b1325132439142109286728391838673b26342535382b372b1729362863276328132613292712130))).map Grid.toRows)
private def box12112_31_gram873_run0 : Option (Grid 12) := box12112_31_gram873_run0Rows.map Grid.ofRows
private theorem box12112_31_gram873_run0_eq : (box12112_31_gram871_right.bind (run row12112Orientation.signs 32 0x21b4b1a4a19442b3b4634263b372a142b432b13242b16491436164514351425154ba9183b563b263b37293626532b432b1325132439142109286728391838673b26342535382b372b1729362863276328132613292712130)) = box12112_31_gram873_run0 := by decide +kernel

private def box12112_31_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram873_run0.bind (run row12112Orientation.signs 12 0x21b4b1a4a19442b3b4634263b372a142b432b13242b16491))).map Grid.toRows)
private def box12112_31_gram873_run32 : Option (Grid 12) := box12112_31_gram873_run32Rows.map Grid.ofRows
private theorem box12112_31_gram873_run32_eq : (box12112_31_gram873_run0.bind (run row12112Orientation.signs 12 0x21b4b1a4a19442b3b4634263b372a142b432b13242b16491)) = box12112_31_gram873_run32 := by decide +kernel

private theorem box12112_31_gram873_run : box12112_31_gram871_right.bind (run row12112Orientation.signs 44 0x21b4b1a4a19442b3b4634263b372a142b432b13242b16491436164514351425154ba9183b563b263b37293626532b432b1325132439142109286728391838673b26342535382b372b1729362863276328132613292712130) = box12112_31_gram873_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x21b4b1a4a19442b3b4634263b372a142b432b13242b16491436164514351425154ba9183b563b263b37293626532b432b1325132439142109286728391838673b26342535382b372b1729362863276328132613292712130 box12112_31_gram873_run0_eq (box12112_31_gram873_run32_eq)

def box12112_31_gram873 : Tree 12 := .close 44 0x21b4b1a4a19442b3b4634263b372a142b432b13242b16491436164514351425154ba9183b563b263b37293626532b432b1325132439142109286728391838673b26342535382b372b1729362863276328132613292712130
private theorem box12112_31_gram873_checked : box12112_31_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram871_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram873_run (by decide +kernel)

def box12112_31_gram871 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724031439193627132927172859183b26393629271752172857283718381528132 2 3 (59953624998288) box12112_31_gram872 box12112_31_gram873
private theorem box12112_31_gram871_checked : box12112_31_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram870_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram871_run box12112_31_gram871_left_eq box12112_31_gram871_right_eq box12112_31_gram872_checked box12112_31_gram873_checked

private def box12112_31_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram870_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b37272859183b263b372b263b3729362b263b372927175217285b26375217285))).map Grid.toRows)
private def box12112_31_gram874_run0 : Option (Grid 12) := box12112_31_gram874_run0Rows.map Grid.ofRows
private theorem box12112_31_gram874_run0_eq : (box12112_31_gram870_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b37272859183b263b372b263b3729362b263b372927175217285b26375217285)) = box12112_31_gram874_run0 := by decide +kernel

private theorem box12112_31_gram874_run : box12112_31_gram870_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b37272859183b263b372b263b3729362b263b372927175217285b26375217285) = box12112_31_gram874_run0 :=
  box12112_31_gram874_run0_eq

private def box12112_31_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram874_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram874_left : Option (Grid 12) := box12112_31_gram874_leftRows.map Grid.ofRows
private theorem box12112_31_gram874_left_eq : splitChild? row12112Orientation.signs box12112_31_gram874_run0 0 0 2 3 (59953624998288) false = box12112_31_gram874_left := by decide +kernel

private def box12112_31_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram874_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram874_right : Option (Grid 12) := box12112_31_gram874_rightRows.map Grid.ofRows
private theorem box12112_31_gram874_right_eq : splitChild? row12112Orientation.signs box12112_31_gram874_run0 0 0 2 3 (59953624998288) true = box12112_31_gram874_right := by decide +kernel

private def box12112_31_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram874_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132a19472835382916261322130))).map Grid.toRows)
private def box12112_31_gram875_run0 : Option (Grid 12) := box12112_31_gram875_run0Rows.map Grid.ofRows
private theorem box12112_31_gram875_run0_eq : (box12112_31_gram874_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132a19472835382916261322130)) = box12112_31_gram875_run0 := by decide +kernel

private theorem box12112_31_gram875_run : box12112_31_gram874_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132a19472835382916261322130) = box12112_31_gram875_run0 :=
  box12112_31_gram875_run0_eq

def box12112_31_gram875 : Tree 12 := .close 14 0x21b7b1a5b563b263b372653271325132a19472835382916261322130
private theorem box12112_31_gram875_checked : box12112_31_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram874_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram875_run (by decide +kernel)

private def box12112_31_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram874_right.bind (run row12112Orientation.signs 32 0x6541643054ba51bab1a5a194b563b372b172b432713243214210428572839183b263b372546140317285b263b3729362653251324391926175217285728391837183b2635382b372936281528132613251326032927175212130))).map Grid.toRows)
private def box12112_31_gram876_run0 : Option (Grid 12) := box12112_31_gram876_run0Rows.map Grid.ofRows
private theorem box12112_31_gram876_run0_eq : (box12112_31_gram874_right.bind (run row12112Orientation.signs 32 0x6541643054ba51bab1a5a194b563b372b172b432713243214210428572839183b263b372546140317285b263b3729362653251324391926175217285728391837183b2635382b372936281528132613251326032927175212130)) = box12112_31_gram876_run0 := by decide +kernel

private def box12112_31_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram876_run0.bind (run row12112Orientation.signs 13 0x6541643054ba51bab1a5a194b563b372b172b432713243214210))).map Grid.toRows)
private def box12112_31_gram876_run32 : Option (Grid 12) := box12112_31_gram876_run32Rows.map Grid.ofRows
private theorem box12112_31_gram876_run32_eq : (box12112_31_gram876_run0.bind (run row12112Orientation.signs 13 0x6541643054ba51bab1a5a194b563b372b172b432713243214210)) = box12112_31_gram876_run32 := by decide +kernel

private theorem box12112_31_gram876_run : box12112_31_gram874_right.bind (run row12112Orientation.signs 45 0x6541643054ba51bab1a5a194b563b372b172b432713243214210428572839183b263b372546140317285b263b3729362653251324391926175217285728391837183b2635382b372936281528132613251326032927175212130) = box12112_31_gram876_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x6541643054ba51bab1a5a194b563b372b172b432713243214210428572839183b263b372546140317285b263b3729362653251324391926175217285728391837183b2635382b372936281528132613251326032927175212130 box12112_31_gram876_run0_eq (box12112_31_gram876_run32_eq)

def box12112_31_gram876 : Tree 12 := .close 45 0x6541643054ba51bab1a5a194b563b372b172b432713243214210428572839183b263b372546140317285b263b3729362653251324391926175217285728391837183b2635382b372936281528132613251326032927175212130
private theorem box12112_31_gram876_checked : box12112_31_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram874_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram876_run (by decide +kernel)

def box12112_31_gram874 : Tree 12 := .split 21 0xb263b372b263b372b263b37272859183b263b372b263b3729362b263b372927175217285b26375217285 2 3 (59953624998288) box12112_31_gram875 box12112_31_gram876
private theorem box12112_31_gram874_checked : box12112_31_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram870_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram874_run box12112_31_gram874_left_eq box12112_31_gram874_right_eq box12112_31_gram875_checked box12112_31_gram876_checked

def box12112_31_gram870 : Tree 12 := .split 0 0x0 2 8 (-131267027983806) box12112_31_gram871 box12112_31_gram874
private theorem box12112_31_gram870_checked : box12112_31_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram862_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram870_run box12112_31_gram870_left_eq box12112_31_gram870_right_eq box12112_31_gram871_checked box12112_31_gram874_checked

def box12112_31_gram862 : Tree 12 := .split 9 0x72857521728575217283b162813251322130 3 6 (33953014083306) box12112_31_gram863 box12112_31_gram870
private theorem box12112_31_gram862_checked : box12112_31_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram861_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram862_run box12112_31_gram862_left_eq box12112_31_gram862_right_eq box12112_31_gram863_checked box12112_31_gram870_checked

private def box12112_31_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram861_right.bind (run row12112Orientation.signs 10 0x7285927175217285752172834253b16251322130))).map Grid.toRows)
private def box12112_31_gram877_run0 : Option (Grid 12) := box12112_31_gram877_run0Rows.map Grid.ofRows
private theorem box12112_31_gram877_run0_eq : (box12112_31_gram861_right.bind (run row12112Orientation.signs 10 0x7285927175217285752172834253b16251322130)) = box12112_31_gram877_run0 := by decide +kernel

private theorem box12112_31_gram877_run : box12112_31_gram861_right.bind (run row12112Orientation.signs 10 0x7285927175217285752172834253b16251322130) = box12112_31_gram877_run0 :=
  box12112_31_gram877_run0_eq

private def box12112_31_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram877_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram877_left : Option (Grid 12) := box12112_31_gram877_leftRows.map Grid.ofRows
private theorem box12112_31_gram877_left_eq : splitChild? row12112Orientation.signs box12112_31_gram877_run0 0 0 3 6 (33953014083306) false = box12112_31_gram877_left := by decide +kernel

private def box12112_31_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram877_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram877_right : Option (Grid 12) := box12112_31_gram877_rightRows.map Grid.ofRows
private theorem box12112_31_gram877_right_eq : splitChild? row12112Orientation.signs box12112_31_gram877_run0 0 0 3 6 (33953014083306) true = box12112_31_gram877_right := by decide +kernel

private def box12112_31_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram877_left.bind (run row12112Orientation.signs 9 0x8673b0637063936290628632763261326032))).map Grid.toRows)
private def box12112_31_gram878_run0 : Option (Grid 12) := box12112_31_gram878_run0Rows.map Grid.ofRows
private theorem box12112_31_gram878_run0_eq : (box12112_31_gram877_left.bind (run row12112Orientation.signs 9 0x8673b0637063936290628632763261326032)) = box12112_31_gram878_run0 := by decide +kernel

private theorem box12112_31_gram878_run : box12112_31_gram877_left.bind (run row12112Orientation.signs 9 0x8673b0637063936290628632763261326032) = box12112_31_gram878_run0 :=
  box12112_31_gram878_run0_eq

private def box12112_31_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram878_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram878_left : Option (Grid 12) := box12112_31_gram878_leftRows.map Grid.ofRows
private theorem box12112_31_gram878_left_eq : splitChild? row12112Orientation.signs box12112_31_gram878_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram878_left := by decide +kernel

private def box12112_31_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram878_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram878_right : Option (Grid 12) := box12112_31_gram878_rightRows.map Grid.ofRows
private theorem box12112_31_gram878_right_eq : splitChild? row12112Orientation.signs box12112_31_gram878_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram878_right := by decide +kernel

private def box12112_31_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram878_left.bind (run row12112Orientation.signs 6 0x306161988196918386328132))).map Grid.toRows)
private def box12112_31_gram879_run0 : Option (Grid 12) := box12112_31_gram879_run0Rows.map Grid.ofRows
private theorem box12112_31_gram879_run0_eq : (box12112_31_gram878_left.bind (run row12112Orientation.signs 6 0x306161988196918386328132)) = box12112_31_gram879_run0 := by decide +kernel

private theorem box12112_31_gram879_run : box12112_31_gram878_left.bind (run row12112Orientation.signs 6 0x306161988196918386328132) = box12112_31_gram879_run0 :=
  box12112_31_gram879_run0_eq

def box12112_31_gram879 : Tree 12 := .close 6 0x306161988196918386328132
private theorem box12112_31_gram879_checked : box12112_31_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram878_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram879_run (by decide +kernel)

private def box12112_31_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram878_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b2634391936292719071b3877285918381528132b860))).map Grid.toRows)
private def box12112_31_gram880_run0 : Option (Grid 12) := box12112_31_gram880_run0Rows.map Grid.ofRows
private theorem box12112_31_gram880_run0_eq : (box12112_31_gram878_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b2634391936292719071b3877285918381528132b860)) = box12112_31_gram880_run0 := by decide +kernel

private theorem box12112_31_gram880_run : box12112_31_gram878_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b2634391936292719071b3877285918381528132b860) = box12112_31_gram880_run0 :=
  box12112_31_gram880_run0_eq

private def box12112_31_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram880_run0 0 0 2 3 (71764633346408) false).map Grid.toRows)
private def box12112_31_gram880_left : Option (Grid 12) := box12112_31_gram880_leftRows.map Grid.ofRows
private theorem box12112_31_gram880_left_eq : splitChild? row12112Orientation.signs box12112_31_gram880_run0 0 0 2 3 (71764633346408) false = box12112_31_gram880_left := by decide +kernel

private def box12112_31_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram880_run0 0 0 2 3 (71764633346408) true).map Grid.toRows)
private def box12112_31_gram880_right : Option (Grid 12) := box12112_31_gram880_rightRows.map Grid.ofRows
private theorem box12112_31_gram880_right_eq : splitChild? row12112Orientation.signs box12112_31_gram880_run0 0 0 2 3 (71764633346408) true = box12112_31_gram880_right := by decide +kernel

private def box12112_31_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram880_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b34243616451425154ba42966194b563b463b263b372b432436164304210b2634063b37240314321b263b3724391421072839183b263b372936265326132513260322130))).map Grid.toRows)
private def box12112_31_gram881_run0 : Option (Grid 12) := box12112_31_gram881_run0Rows.map Grid.ofRows
private theorem box12112_31_gram881_run0_eq : (box12112_31_gram880_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b34243616451425154ba42966194b563b463b263b372b432436164304210b2634063b37240314321b263b3724391421072839183b263b372936265326132513260322130)) = box12112_31_gram881_run0 := by decide +kernel

private def box12112_31_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram881_run0.bind (run row12112Orientation.signs 6 0x42b3b2634263b372b3424361))).map Grid.toRows)
private def box12112_31_gram881_run32 : Option (Grid 12) := box12112_31_gram881_run32Rows.map Grid.ofRows
private theorem box12112_31_gram881_run32_eq : (box12112_31_gram881_run0.bind (run row12112Orientation.signs 6 0x42b3b2634263b372b3424361)) = box12112_31_gram881_run32 := by decide +kernel

private theorem box12112_31_gram881_run : box12112_31_gram880_left.bind (run row12112Orientation.signs 38 0x42b3b2634263b372b34243616451425154ba42966194b563b463b263b372b432436164304210b2634063b37240314321b263b3724391421072839183b263b372936265326132513260322130) = box12112_31_gram881_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x42b3b2634263b372b34243616451425154ba42966194b563b463b263b372b432436164304210b2634063b37240314321b263b3724391421072839183b263b372936265326132513260322130 box12112_31_gram881_run0_eq (box12112_31_gram881_run32_eq)

def box12112_31_gram881 : Tree 12 := .close 38 0x42b3b2634263b372b34243616451425154ba42966194b563b463b263b372b432436164304210b2634063b37240314321b263b3724391421072839183b263b372936265326132513260322130
private theorem box12112_31_gram881_checked : box12112_31_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram880_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram881_run (by decide +kernel)

private def box12112_31_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram880_right.bind (run row12112Orientation.signs 32 0x86418690643081968096908681939183936284919271907190314031432186909286918370639362906276324391869042109286728391837183867390628152863276328132613260322130))).map Grid.toRows)
private def box12112_31_gram882_run0 : Option (Grid 12) := box12112_31_gram882_run0Rows.map Grid.ofRows
private theorem box12112_31_gram882_run0_eq : (box12112_31_gram880_right.bind (run row12112Orientation.signs 32 0x86418690643081968096908681939183936284919271907190314031432186909286918370639362906276324391869042109286728391837183867390628152863276328132613260322130)) = box12112_31_gram882_run0 := by decide +kernel

private def box12112_31_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram882_run0.bind (run row12112Orientation.signs 6 0x864186906430819680969086))).map Grid.toRows)
private def box12112_31_gram882_run32 : Option (Grid 12) := box12112_31_gram882_run32Rows.map Grid.ofRows
private theorem box12112_31_gram882_run32_eq : (box12112_31_gram882_run0.bind (run row12112Orientation.signs 6 0x864186906430819680969086)) = box12112_31_gram882_run32 := by decide +kernel

private theorem box12112_31_gram882_run : box12112_31_gram880_right.bind (run row12112Orientation.signs 38 0x86418690643081968096908681939183936284919271907190314031432186909286918370639362906276324391869042109286728391837183867390628152863276328132613260322130) = box12112_31_gram882_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x86418690643081968096908681939183936284919271907190314031432186909286918370639362906276324391869042109286728391837183867390628152863276328132613260322130 box12112_31_gram882_run0_eq (box12112_31_gram882_run32_eq)

def box12112_31_gram882 : Tree 12 := .close 38 0x86418690643081968096908681939183936284919271907190314031432186909286918370639362906276324391869042109286728391837183867390628152863276328132613260322130
private theorem box12112_31_gram882_checked : box12112_31_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram880_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram882_run (by decide +kernel)

def box12112_31_gram880 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b2634391936292719071b3877285918381528132b860 2 3 (71764633346408) box12112_31_gram881 box12112_31_gram882
private theorem box12112_31_gram880_checked : box12112_31_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram878_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram880_run box12112_31_gram880_left_eq box12112_31_gram880_right_eq box12112_31_gram881_checked box12112_31_gram882_checked

def box12112_31_gram878 : Tree 12 := .split 9 0x8673b0637063936290628632763261326032 2 8 (-131267027983806) box12112_31_gram879 box12112_31_gram880
private theorem box12112_31_gram878_checked : box12112_31_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram877_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram878_run box12112_31_gram878_left_eq box12112_31_gram878_right_eq box12112_31_gram879_checked box12112_31_gram880_checked

private def box12112_31_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram877_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639362867376326132))).map Grid.toRows)
private def box12112_31_gram883_run0 : Option (Grid 12) := box12112_31_gram883_run0Rows.map Grid.ofRows
private theorem box12112_31_gram883_run0_eq : (box12112_31_gram877_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639362867376326132)) = box12112_31_gram883_run0 := by decide +kernel

private theorem box12112_31_gram883_run : box12112_31_gram877_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639362867376326132) = box12112_31_gram883_run0 :=
  box12112_31_gram883_run0_eq

private def box12112_31_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram883_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram883_left : Option (Grid 12) := box12112_31_gram883_leftRows.map Grid.ofRows
private theorem box12112_31_gram883_left_eq : splitChild? row12112Orientation.signs box12112_31_gram883_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram883_left := by decide +kernel

private def box12112_31_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram883_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram883_right : Option (Grid 12) := box12112_31_gram883_rightRows.map Grid.ofRows
private theorem box12112_31_gram883_right_eq : splitChild? row12112Orientation.signs box12112_31_gram883_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram883_right := by decide +kernel

private def box12112_31_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram883_left.bind (run row12112Orientation.signs 32 0x764374b276826382b4327432869174816481438172814281846182318621619881968493429381939183b2638692b37293624391927192867285728391837183b263b37286328132))).map Grid.toRows)
private def box12112_31_gram884_run0 : Option (Grid 12) := box12112_31_gram884_run0Rows.map Grid.ofRows
private theorem box12112_31_gram884_run0_eq : (box12112_31_gram883_left.bind (run row12112Orientation.signs 32 0x764374b276826382b4327432869174816481438172814281846182318621619881968493429381939183b2638692b37293624391927192867285728391837183b263b37286328132)) = box12112_31_gram884_run0 := by decide +kernel

private def box12112_31_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram884_run0.bind (run row12112Orientation.signs 4 0x764374b276826382))).map Grid.toRows)
private def box12112_31_gram884_run32 : Option (Grid 12) := box12112_31_gram884_run32Rows.map Grid.ofRows
private theorem box12112_31_gram884_run32_eq : (box12112_31_gram884_run0.bind (run row12112Orientation.signs 4 0x764374b276826382)) = box12112_31_gram884_run32 := by decide +kernel

private theorem box12112_31_gram884_run : box12112_31_gram883_left.bind (run row12112Orientation.signs 36 0x764374b276826382b4327432869174816481438172814281846182318621619881968493429381939183b2638692b37293624391927192867285728391837183b263b37286328132) = box12112_31_gram884_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x764374b276826382b4327432869174816481438172814281846182318621619881968493429381939183b2638692b37293624391927192867285728391837183b263b37286328132 box12112_31_gram884_run0_eq (box12112_31_gram884_run32_eq)

def box12112_31_gram884 : Tree 12 := .close 36 0x764374b276826382b4327432869174816481438172814281846182318621619881968493429381939183b2638692b37293624391927192867285728391837183b263b37286328132
private theorem box12112_31_gram884_checked : box12112_31_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram883_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram884_run (by decide +kernel)

private def box12112_31_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram883_right.bind (run row12112Orientation.signs 3 0xb263b3727285))).map Grid.toRows)
private def box12112_31_gram885_run0 : Option (Grid 12) := box12112_31_gram885_run0Rows.map Grid.ofRows
private theorem box12112_31_gram885_run0_eq : (box12112_31_gram883_right.bind (run row12112Orientation.signs 3 0xb263b3727285)) = box12112_31_gram885_run0 := by decide +kernel

private theorem box12112_31_gram885_run : box12112_31_gram883_right.bind (run row12112Orientation.signs 3 0xb263b3727285) = box12112_31_gram885_run0 :=
  box12112_31_gram885_run0_eq

private def box12112_31_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram885_run0 0 0 2 3 (71764633346408) false).map Grid.toRows)
private def box12112_31_gram885_left : Option (Grid 12) := box12112_31_gram885_leftRows.map Grid.ofRows
private theorem box12112_31_gram885_left_eq : splitChild? row12112Orientation.signs box12112_31_gram885_run0 0 0 2 3 (71764633346408) false = box12112_31_gram885_left := by decide +kernel

private def box12112_31_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram885_run0 0 0 2 3 (71764633346408) true).map Grid.toRows)
private def box12112_31_gram885_right : Option (Grid 12) := box12112_31_gram885_rightRows.map Grid.ofRows
private theorem box12112_31_gram885_right_eq : splitChild? row12112Orientation.signs box12112_31_gram885_run0 0 0 2 3 (71764633346408) true = box12112_31_gram885_right := by decide +kernel

private def box12112_31_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram885_left.bind (run row12112Orientation.signs 31 0xb241b42142634361645142514321421054bab563b372b172b43240314321b263b37243914210728391837183b263b3729362815265328132613251322130))).map Grid.toRows)
private def box12112_31_gram886_run0 : Option (Grid 12) := box12112_31_gram886_run0Rows.map Grid.ofRows
private theorem box12112_31_gram886_run0_eq : (box12112_31_gram885_left.bind (run row12112Orientation.signs 31 0xb241b42142634361645142514321421054bab563b372b172b43240314321b263b37243914210728391837183b263b3729362815265328132613251322130)) = box12112_31_gram886_run0 := by decide +kernel

private theorem box12112_31_gram886_run : box12112_31_gram885_left.bind (run row12112Orientation.signs 31 0xb241b42142634361645142514321421054bab563b372b172b43240314321b263b37243914210728391837183b263b3729362815265328132613251322130) = box12112_31_gram886_run0 :=
  box12112_31_gram886_run0_eq

def box12112_31_gram886 : Tree 12 := .close 31 0xb241b42142634361645142514321421054bab563b372b172b43240314321b263b37243914210728391837183b263b3729362815265328132613251322130
private theorem box12112_31_gram886_checked : box12112_31_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram885_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram886_run (by decide +kernel)

private def box12112_31_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram885_right.bind (run row12112Orientation.signs 32 0xb241b4214230b26342634063b372b172b43243614031432164304210b2634063b37240314321b263b37243914210728391837183b2634253b37281528132613260322130))).map Grid.toRows)
private def box12112_31_gram887_run0 : Option (Grid 12) := box12112_31_gram887_run0Rows.map Grid.ofRows
private theorem box12112_31_gram887_run0_eq : (box12112_31_gram885_right.bind (run row12112Orientation.signs 32 0xb241b4214230b26342634063b372b172b43243614031432164304210b2634063b37240314321b263b37243914210728391837183b2634253b37281528132613260322130)) = box12112_31_gram887_run0 := by decide +kernel

private def box12112_31_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram887_run0.bind (run row12112Orientation.signs 2 0xb241b421))).map Grid.toRows)
private def box12112_31_gram887_run32 : Option (Grid 12) := box12112_31_gram887_run32Rows.map Grid.ofRows
private theorem box12112_31_gram887_run32_eq : (box12112_31_gram887_run0.bind (run row12112Orientation.signs 2 0xb241b421)) = box12112_31_gram887_run32 := by decide +kernel

private theorem box12112_31_gram887_run : box12112_31_gram885_right.bind (run row12112Orientation.signs 34 0xb241b4214230b26342634063b372b172b43243614031432164304210b2634063b37240314321b263b37243914210728391837183b2634253b37281528132613260322130) = box12112_31_gram887_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb241b4214230b26342634063b372b172b43243614031432164304210b2634063b37240314321b263b37243914210728391837183b2634253b37281528132613260322130 box12112_31_gram887_run0_eq (box12112_31_gram887_run32_eq)

def box12112_31_gram887 : Tree 12 := .close 34 0xb241b4214230b26342634063b372b172b43243614031432164304210b2634063b37240314321b263b37243914210728391837183b2634253b37281528132613260322130
private theorem box12112_31_gram887_checked : box12112_31_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram885_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram887_run (by decide +kernel)

def box12112_31_gram885 : Tree 12 := .split 3 0xb263b3727285 2 3 (71764633346408) box12112_31_gram886 box12112_31_gram887
private theorem box12112_31_gram885_checked : box12112_31_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram883_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram885_run box12112_31_gram885_left_eq box12112_31_gram885_right_eq box12112_31_gram886_checked box12112_31_gram887_checked

def box12112_31_gram883 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639362867376326132 2 8 (-131267027983806) box12112_31_gram884 box12112_31_gram885
private theorem box12112_31_gram883_checked : box12112_31_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram877_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram883_run box12112_31_gram883_left_eq box12112_31_gram883_right_eq box12112_31_gram884_checked box12112_31_gram885_checked

def box12112_31_gram877 : Tree 12 := .split 10 0x7285927175217285752172834253b16251322130 3 6 (33953014083306) box12112_31_gram878 box12112_31_gram883
private theorem box12112_31_gram877_checked : box12112_31_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram861_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram877_run box12112_31_gram877_left_eq box12112_31_gram877_right_eq box12112_31_gram878_checked box12112_31_gram883_checked

def box12112_31_gram861 : Tree 12 := .split 0 0x0 2 3 (65859129172348) box12112_31_gram862 box12112_31_gram877
private theorem box12112_31_gram861_checked : box12112_31_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram857_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram861_run box12112_31_gram861_left_eq box12112_31_gram861_right_eq box12112_31_gram862_checked box12112_31_gram877_checked

def box12112_31_gram857 : Tree 12 := .split 5 0x86735163516265326132 2 8 (-142471575078896) box12112_31_gram858 box12112_31_gram861
theorem box12112_31_gram857_checked : box12112_31_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram856_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram857_run box12112_31_gram857_left_eq box12112_31_gram857_right_eq box12112_31_gram858_checked box12112_31_gram861_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
