module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_15_gram159_run : box30129_15_gram133_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram133_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram133_right

private def box30129_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram133_right 0 0 5 8 (-87716135059858) false).map Grid.toRows)
private def box30129_15_gram159_left : Option (Grid 12) := box30129_15_gram159_leftRows.map Grid.ofRows
private theorem box30129_15_gram159_left_eq : splitChild? row30129Orientation.signs box30129_15_gram133_right 0 0 5 8 (-87716135059858) false = box30129_15_gram159_left := by decide +kernel

private def box30129_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram133_right 0 0 5 8 (-87716135059858) true).map Grid.toRows)
private def box30129_15_gram159_right : Option (Grid 12) := box30129_15_gram159_rightRows.map Grid.ofRows
private theorem box30129_15_gram159_right_eq : splitChild? row30129Orientation.signs box30129_15_gram133_right 0 0 5 8 (-87716135059858) true = box30129_15_gram159_right := by decide +kernel

private def box30129_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram159_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram160_run0 : Option (Grid 12) := box30129_15_gram160_run0Rows.map Grid.ofRows
private theorem box30129_15_gram160_run0_eq : (box30129_15_gram159_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram160_run0 := by decide +kernel

private theorem box30129_15_gram160_run : box30129_15_gram159_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram160_run0 :=
  box30129_15_gram160_run0_eq

def box30129_15_gram160 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram160_checked : box30129_15_gram160.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram159_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram160_run (by decide +kernel)

private theorem box30129_15_gram161_run : box30129_15_gram159_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram159_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram159_right

private def box30129_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram159_right 0 0 4 5 (159047404308879) false).map Grid.toRows)
private def box30129_15_gram161_left : Option (Grid 12) := box30129_15_gram161_leftRows.map Grid.ofRows
private theorem box30129_15_gram161_left_eq : splitChild? row30129Orientation.signs box30129_15_gram159_right 0 0 4 5 (159047404308879) false = box30129_15_gram161_left := by decide +kernel

private def box30129_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram159_right 0 0 4 5 (159047404308879) true).map Grid.toRows)
private def box30129_15_gram161_right : Option (Grid 12) := box30129_15_gram161_rightRows.map Grid.ofRows
private theorem box30129_15_gram161_right_eq : splitChild? row30129Orientation.signs box30129_15_gram159_right 0 0 4 5 (159047404308879) true = box30129_15_gram161_right := by decide +kernel

private def box30129_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram161_left.bind (run row30129Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box30129_15_gram162_run0 : Option (Grid 12) := box30129_15_gram162_run0Rows.map Grid.ofRows
private theorem box30129_15_gram162_run0_eq : (box30129_15_gram161_left.bind (run row30129Orientation.signs 2 0x91544251)) = box30129_15_gram162_run0 := by decide +kernel

private theorem box30129_15_gram162_run : box30129_15_gram161_left.bind (run row30129Orientation.signs 2 0x91544251) = box30129_15_gram162_run0 :=
  box30129_15_gram162_run0_eq

private def box30129_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram162_run0 0 0 2 8 (-108850583747741) false).map Grid.toRows)
private def box30129_15_gram162_left : Option (Grid 12) := box30129_15_gram162_leftRows.map Grid.ofRows
private theorem box30129_15_gram162_left_eq : splitChild? row30129Orientation.signs box30129_15_gram162_run0 0 0 2 8 (-108850583747741) false = box30129_15_gram162_left := by decide +kernel

private def box30129_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram162_run0 0 0 2 8 (-108850583747741) true).map Grid.toRows)
private def box30129_15_gram162_right : Option (Grid 12) := box30129_15_gram162_rightRows.map Grid.ofRows
private theorem box30129_15_gram162_right_eq : splitChild? row30129Orientation.signs box30129_15_gram162_run0 0 0 2 8 (-108850583747741) true = box30129_15_gram162_right := by decide +kernel

private def box30129_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram162_left.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_15_gram163_run0 : Option (Grid 12) := box30129_15_gram163_run0Rows.map Grid.ofRows
private theorem box30129_15_gram163_run0_eq : (box30129_15_gram162_left.bind (run row30129Orientation.signs 1 0x8652)) = box30129_15_gram163_run0 := by decide +kernel

private theorem box30129_15_gram163_run : box30129_15_gram162_left.bind (run row30129Orientation.signs 1 0x8652) = box30129_15_gram163_run0 :=
  box30129_15_gram163_run0_eq

private def box30129_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram163_run0 0 0 5 8 (-58796253506730) false).map Grid.toRows)
private def box30129_15_gram163_left : Option (Grid 12) := box30129_15_gram163_leftRows.map Grid.ofRows
private theorem box30129_15_gram163_left_eq : splitChild? row30129Orientation.signs box30129_15_gram163_run0 0 0 5 8 (-58796253506730) false = box30129_15_gram163_left := by decide +kernel

private def box30129_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram163_run0 0 0 5 8 (-58796253506730) true).map Grid.toRows)
private def box30129_15_gram163_right : Option (Grid 12) := box30129_15_gram163_rightRows.map Grid.ofRows
private theorem box30129_15_gram163_right_eq : splitChild? row30129Orientation.signs box30129_15_gram163_run0 0 0 5 8 (-58796253506730) true = box30129_15_gram163_right := by decide +kernel

private def box30129_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram163_left.bind (run row30129Orientation.signs 25 0x219442b886b5b265b2946582425186b52194658242b886b5b265658286b5658286b5658286b5658286b5b485b285a2856582))).map Grid.toRows)
private def box30129_15_gram164_run0 : Option (Grid 12) := box30129_15_gram164_run0Rows.map Grid.ofRows
private theorem box30129_15_gram164_run0_eq : (box30129_15_gram163_left.bind (run row30129Orientation.signs 25 0x219442b886b5b265b2946582425186b52194658242b886b5b265658286b5658286b5658286b5658286b5b485b285a2856582)) = box30129_15_gram164_run0 := by decide +kernel

private theorem box30129_15_gram164_run : box30129_15_gram163_left.bind (run row30129Orientation.signs 25 0x219442b886b5b265b2946582425186b52194658242b886b5b265658286b5658286b5658286b5658286b5b485b285a2856582) = box30129_15_gram164_run0 :=
  box30129_15_gram164_run0_eq

private def box30129_15_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram164_run0 0 0 4 5 (138165150853548) false).map Grid.toRows)
private def box30129_15_gram164_left : Option (Grid 12) := box30129_15_gram164_leftRows.map Grid.ofRows
private theorem box30129_15_gram164_left_eq : splitChild? row30129Orientation.signs box30129_15_gram164_run0 0 0 4 5 (138165150853548) false = box30129_15_gram164_left := by decide +kernel

private def box30129_15_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram164_run0 0 0 4 5 (138165150853548) true).map Grid.toRows)
private def box30129_15_gram164_right : Option (Grid 12) := box30129_15_gram164_rightRows.map Grid.ofRows
private theorem box30129_15_gram164_right_eq : splitChild? row30129Orientation.signs box30129_15_gram164_run0 0 0 4 5 (138165150853548) true = box30129_15_gram164_right := by decide +kernel

private def box30129_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram164_left.bind (run row30129Orientation.signs 4 0x4251915421544251))).map Grid.toRows)
private def box30129_15_gram165_run0 : Option (Grid 12) := box30129_15_gram165_run0Rows.map Grid.ofRows
private theorem box30129_15_gram165_run0_eq : (box30129_15_gram164_left.bind (run row30129Orientation.signs 4 0x4251915421544251)) = box30129_15_gram165_run0 := by decide +kernel

private theorem box30129_15_gram165_run : box30129_15_gram164_left.bind (run row30129Orientation.signs 4 0x4251915421544251) = box30129_15_gram165_run0 :=
  box30129_15_gram165_run0_eq

private def box30129_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram165_run0 0 0 2 8 (-125658629398024) false).map Grid.toRows)
private def box30129_15_gram165_left : Option (Grid 12) := box30129_15_gram165_leftRows.map Grid.ofRows
private theorem box30129_15_gram165_left_eq : splitChild? row30129Orientation.signs box30129_15_gram165_run0 0 0 2 8 (-125658629398024) false = box30129_15_gram165_left := by decide +kernel

private def box30129_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram165_run0 0 0 2 8 (-125658629398024) true).map Grid.toRows)
private def box30129_15_gram165_right : Option (Grid 12) := box30129_15_gram165_rightRows.map Grid.ofRows
private theorem box30129_15_gram165_right_eq : splitChild? row30129Orientation.signs box30129_15_gram165_run0 0 0 2 8 (-125658629398024) true = box30129_15_gram165_right := by decide +kernel

private def box30129_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram165_left.bind (run row30129Orientation.signs 31 0xb561612061b5b165b19461546054406261526052645150416120215460546582406260525042405164b842b886b56485b185b265b2946582865281525042))).map Grid.toRows)
private def box30129_15_gram166_run0 : Option (Grid 12) := box30129_15_gram166_run0Rows.map Grid.ofRows
private theorem box30129_15_gram166_run0_eq : (box30129_15_gram165_left.bind (run row30129Orientation.signs 31 0xb561612061b5b165b19461546054406261526052645150416120215460546582406260525042405164b842b886b56485b185b265b2946582865281525042)) = box30129_15_gram166_run0 := by decide +kernel

private theorem box30129_15_gram166_run : box30129_15_gram165_left.bind (run row30129Orientation.signs 31 0xb561612061b5b165b19461546054406261526052645150416120215460546582406260525042405164b842b886b56485b185b265b2946582865281525042) = box30129_15_gram166_run0 :=
  box30129_15_gram166_run0_eq

def box30129_15_gram166 : Tree 12 := .close 31 0xb561612061b5b165b19461546054406261526052645150416120215460546582406260525042405164b842b886b56485b185b265b2946582865281525042
private theorem box30129_15_gram166_checked : box30129_15_gram166.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram165_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram166_run (by decide +kernel)

private def box30129_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram165_right.bind (run row30129Orientation.signs 25 0x4062405250b142b864b560b5b265b194b0546582b482b562b062b05260525042405164b842b886b5b265b2846582b4825042))).map Grid.toRows)
private def box30129_15_gram167_run0 : Option (Grid 12) := box30129_15_gram167_run0Rows.map Grid.ofRows
private theorem box30129_15_gram167_run0_eq : (box30129_15_gram165_right.bind (run row30129Orientation.signs 25 0x4062405250b142b864b560b5b265b194b0546582b482b562b062b05260525042405164b842b886b5b265b2846582b4825042)) = box30129_15_gram167_run0 := by decide +kernel

private theorem box30129_15_gram167_run : box30129_15_gram165_right.bind (run row30129Orientation.signs 25 0x4062405250b142b864b560b5b265b194b0546582b482b562b062b05260525042405164b842b886b5b265b2846582b4825042) = box30129_15_gram167_run0 :=
  box30129_15_gram167_run0_eq

def box30129_15_gram167 : Tree 12 := .close 25 0x4062405250b142b864b560b5b265b194b0546582b482b562b062b05260525042405164b842b886b5b265b2846582b4825042
private theorem box30129_15_gram167_checked : box30129_15_gram167.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram165_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram167_run (by decide +kernel)

def box30129_15_gram165 : Tree 12 := .split 4 0x4251915421544251 2 8 (-125658629398024) box30129_15_gram166 box30129_15_gram167
private theorem box30129_15_gram165_checked : box30129_15_gram165.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram164_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram165_run box30129_15_gram165_left_eq box30129_15_gram165_right_eq box30129_15_gram166_checked box30129_15_gram167_checked

private def box30129_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram164_right.bind (run row30129Orientation.signs 32 0x60737642604240716451704171807063658280624062615280526052764250b1645142b886b564b572a56485b26561b4b0a46582b062615250424051a04142b886b564b5b265b2946054b0926582a04290425042425164b842b886b581b5ba85b26587a4b594b294b194a25421549051405142b87195b485a485b26575a4b29491546582a052504242515041))).map Grid.toRows)
private def box30129_15_gram168_run0 : Option (Grid 12) := box30129_15_gram168_run0Rows.map Grid.ofRows
private theorem box30129_15_gram168_run0_eq : (box30129_15_gram164_right.bind (run row30129Orientation.signs 32 0x60737642604240716451704171807063658280624062615280526052764250b1645142b886b564b572a56485b26561b4b0a46582b062615250424051a04142b886b564b5b265b2946054b0926582a04290425042425164b842b886b581b5ba85b26587a4b594b294b194a25421549051405142b87195b485a485b26575a4b29491546582a052504242515041)) = box30129_15_gram168_run0 := by decide +kernel

private def box30129_15_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram168_run0.bind (run row30129Orientation.signs 32 0x60737642604240716451704171807063658280624062615280526052764250b1645142b886b564b572a56485b26561b4b0a46582b062615250424051a04142b886b564b5b265b2946054b092))).map Grid.toRows)
private def box30129_15_gram168_run32 : Option (Grid 12) := box30129_15_gram168_run32Rows.map Grid.ofRows
private theorem box30129_15_gram168_run32_eq : (box30129_15_gram168_run0.bind (run row30129Orientation.signs 32 0x60737642604240716451704171807063658280624062615280526052764250b1645142b886b564b572a56485b26561b4b0a46582b062615250424051a04142b886b564b5b265b2946054b092)) = box30129_15_gram168_run32 := by decide +kernel

private def box30129_15_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram168_run32.bind (run row30129Orientation.signs 6 0x607376426042407164517041))).map Grid.toRows)
private def box30129_15_gram168_run64 : Option (Grid 12) := box30129_15_gram168_run64Rows.map Grid.ofRows
private theorem box30129_15_gram168_run64_eq : (box30129_15_gram168_run32.bind (run row30129Orientation.signs 6 0x607376426042407164517041)) = box30129_15_gram168_run64 := by decide +kernel

private theorem box30129_15_gram168_run : box30129_15_gram164_right.bind (run row30129Orientation.signs 70 0x60737642604240716451704171807063658280624062615280526052764250b1645142b886b564b572a56485b26561b4b0a46582b062615250424051a04142b886b564b5b265b2946054b0926582a04290425042425164b842b886b581b5ba85b26587a4b594b294b194a25421549051405142b87195b485a485b26575a4b29491546582a052504242515041) = box30129_15_gram168_run64 :=
  run_from_eq row30129Orientation.signs 32 38 0x60737642604240716451704171807063658280624062615280526052764250b1645142b886b564b572a56485b26561b4b0a46582b062615250424051a04142b886b564b5b265b2946054b0926582a04290425042425164b842b886b581b5ba85b26587a4b594b294b194a25421549051405142b87195b485a485b26575a4b29491546582a052504242515041 box30129_15_gram168_run0_eq (run_from_eq row30129Orientation.signs 32 6 0x60737642604240716451704171807063658280624062615280526052764250b1645142b886b564b572a56485b26561b4b0a46582b062615250424051a04142b886b564b5b265b2946054b092 box30129_15_gram168_run32_eq (box30129_15_gram168_run64_eq))

def box30129_15_gram168 : Tree 12 := .close 70 0x60737642604240716451704171807063658280624062615280526052764250b1645142b886b564b572a56485b26561b4b0a46582b062615250424051a04142b886b564b5b265b2946054b0926582a04290425042425164b842b886b581b5ba85b26587a4b594b294b194a25421549051405142b87195b485a485b26575a4b29491546582a052504242515041
private theorem box30129_15_gram168_checked : box30129_15_gram168.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram164_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram168_run (by decide +kernel)

def box30129_15_gram164 : Tree 12 := .split 25 0x219442b886b5b265b2946582425186b52194658242b886b5b265658286b5658286b5658286b5658286b5b485b285a2856582 4 5 (138165150853548) box30129_15_gram165 box30129_15_gram168
private theorem box30129_15_gram164_checked : box30129_15_gram164.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram163_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram164_run box30129_15_gram164_left_eq box30129_15_gram164_right_eq box30129_15_gram165_checked box30129_15_gram168_checked

private def box30129_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram163_right.bind (run row30129Orientation.signs 31 0x42b886b5b265219465828652425142b886b5b265219465828652425186b52194658242b886b56582865286b5658286b56582b265865286b5b28565828652))).map Grid.toRows)
private def box30129_15_gram169_run0 : Option (Grid 12) := box30129_15_gram169_run0Rows.map Grid.ofRows
private theorem box30129_15_gram169_run0_eq : (box30129_15_gram163_right.bind (run row30129Orientation.signs 31 0x42b886b5b265219465828652425142b886b5b265219465828652425186b52194658242b886b56582865286b5658286b56582b265865286b5b28565828652)) = box30129_15_gram169_run0 := by decide +kernel

private theorem box30129_15_gram169_run : box30129_15_gram163_right.bind (run row30129Orientation.signs 31 0x42b886b5b265219465828652425142b886b5b265219465828652425186b52194658242b886b56582865286b5658286b56582b265865286b5b28565828652) = box30129_15_gram169_run0 :=
  box30129_15_gram169_run0_eq

private def box30129_15_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram169_run0 0 0 4 5 (138165150853548) false).map Grid.toRows)
private def box30129_15_gram169_left : Option (Grid 12) := box30129_15_gram169_leftRows.map Grid.ofRows
private theorem box30129_15_gram169_left_eq : splitChild? row30129Orientation.signs box30129_15_gram169_run0 0 0 4 5 (138165150853548) false = box30129_15_gram169_left := by decide +kernel

private def box30129_15_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram169_run0 0 0 4 5 (138165150853548) true).map Grid.toRows)
private def box30129_15_gram169_right : Option (Grid 12) := box30129_15_gram169_rightRows.map Grid.ofRows
private theorem box30129_15_gram169_right_eq : splitChild? row30129Orientation.signs box30129_15_gram169_run0 0 0 4 5 (138165150853548) true = box30129_15_gram169_right := by decide +kernel

private def box30129_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram169_left.bind (run row30129Orientation.signs 16 0x65416150642061206085805240525041406260545042405164b8648550424251))).map Grid.toRows)
private def box30129_15_gram170_run0 : Option (Grid 12) := box30129_15_gram170_run0Rows.map Grid.ofRows
private theorem box30129_15_gram170_run0_eq : (box30129_15_gram169_left.bind (run row30129Orientation.signs 16 0x65416150642061206085805240525041406260545042405164b8648550424251)) = box30129_15_gram170_run0 := by decide +kernel

private theorem box30129_15_gram170_run : box30129_15_gram169_left.bind (run row30129Orientation.signs 16 0x65416150642061206085805240525041406260545042405164b8648550424251) = box30129_15_gram170_run0 :=
  box30129_15_gram170_run0_eq

def box30129_15_gram170 : Tree 12 := .close 16 0x65416150642061206085805240525041406260545042405164b8648550424251
private theorem box30129_15_gram170_checked : box30129_15_gram170.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram169_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram170_run (by decide +kernel)

private def box30129_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram169_right.bind (run row30129Orientation.signs 29 0x20644062405260424051504164206485605465824062865250424251405164b842b886b5b48564856085b2652154658286528052504242515041))).map Grid.toRows)
private def box30129_15_gram171_run0 : Option (Grid 12) := box30129_15_gram171_run0Rows.map Grid.ofRows
private theorem box30129_15_gram171_run0_eq : (box30129_15_gram169_right.bind (run row30129Orientation.signs 29 0x20644062405260424051504164206485605465824062865250424251405164b842b886b5b48564856085b2652154658286528052504242515041)) = box30129_15_gram171_run0 := by decide +kernel

private theorem box30129_15_gram171_run : box30129_15_gram169_right.bind (run row30129Orientation.signs 29 0x20644062405260424051504164206485605465824062865250424251405164b842b886b5b48564856085b2652154658286528052504242515041) = box30129_15_gram171_run0 :=
  box30129_15_gram171_run0_eq

def box30129_15_gram171 : Tree 12 := .close 29 0x20644062405260424051504164206485605465824062865250424251405164b842b886b5b48564856085b2652154658286528052504242515041
private theorem box30129_15_gram171_checked : box30129_15_gram171.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram169_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram171_run (by decide +kernel)

def box30129_15_gram169 : Tree 12 := .split 31 0x42b886b5b265219465828652425142b886b5b265219465828652425186b52194658242b886b56582865286b5658286b56582b265865286b5b28565828652 4 5 (138165150853548) box30129_15_gram170 box30129_15_gram171
private theorem box30129_15_gram169_checked : box30129_15_gram169.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram163_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram169_run box30129_15_gram169_left_eq box30129_15_gram169_right_eq box30129_15_gram170_checked box30129_15_gram171_checked

def box30129_15_gram163 : Tree 12 := .split 1 0x8652 5 8 (-58796253506730) box30129_15_gram164 box30129_15_gram169
private theorem box30129_15_gram163_checked : box30129_15_gram163.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram162_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram163_run box30129_15_gram163_left_eq box30129_15_gram163_right_eq box30129_15_gram164_checked box30129_15_gram169_checked

private def box30129_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram162_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582))).map Grid.toRows)
private def box30129_15_gram172_run0 : Option (Grid 12) := box30129_15_gram172_run0Rows.map Grid.ofRows
private theorem box30129_15_gram172_run0_eq : (box30129_15_gram162_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582)) = box30129_15_gram172_run0 := by decide +kernel

private theorem box30129_15_gram172_run : box30129_15_gram162_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582) = box30129_15_gram172_run0 :=
  box30129_15_gram172_run0_eq

private def box30129_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram172_run0 0 0 5 8 (-58796253506730) false).map Grid.toRows)
private def box30129_15_gram172_left : Option (Grid 12) := box30129_15_gram172_leftRows.map Grid.ofRows
private theorem box30129_15_gram172_left_eq : splitChild? row30129Orientation.signs box30129_15_gram172_run0 0 0 5 8 (-58796253506730) false = box30129_15_gram172_left := by decide +kernel

private def box30129_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram172_run0 0 0 5 8 (-58796253506730) true).map Grid.toRows)
private def box30129_15_gram172_right : Option (Grid 12) := box30129_15_gram172_rightRows.map Grid.ofRows
private theorem box30129_15_gram172_right_eq : splitChild? row30129Orientation.signs box30129_15_gram172_run0 0 0 5 8 (-58796253506730) true = box30129_15_gram172_right := by decide +kernel

private def box30129_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram172_left.bind (run row30129Orientation.signs 32 0x42b864b5b265b165b2846154658261526451425161ba64b842b8a6b5ba85a685b185b265b19486b26582b482b56281526152b265b284215486b2658242b8b265b28486b26582b5624251b265b284215486b2a6826582425142b8b265215486b26582b562b28486b2425142b8b2656582b5622194b28486b242b8b28442512194425142b886b5b2a5ba85b485a285))).map Grid.toRows)
private def box30129_15_gram173_run0 : Option (Grid 12) := box30129_15_gram173_run0Rows.map Grid.ofRows
private theorem box30129_15_gram173_run0_eq : (box30129_15_gram172_left.bind (run row30129Orientation.signs 32 0x42b864b5b265b165b2846154658261526451425161ba64b842b8a6b5ba85a685b185b265b19486b26582b482b56281526152b265b284215486b2658242b8b265b28486b26582b5624251b265b284215486b2a6826582425142b8b265215486b26582b562b28486b2425142b8b2656582b5622194b28486b242b8b28442512194425142b886b5b2a5ba85b485a285)) = box30129_15_gram173_run0 := by decide +kernel

private def box30129_15_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram173_run0.bind (run row30129Orientation.signs 32 0x42b864b5b265b165b2846154658261526451425161ba64b842b8a6b5ba85a685b185b265b19486b26582b482b56281526152b265b284215486b2658242b8b265b28486b26582b5624251b265b284))).map Grid.toRows)
private def box30129_15_gram173_run32 : Option (Grid 12) := box30129_15_gram173_run32Rows.map Grid.ofRows
private theorem box30129_15_gram173_run32_eq : (box30129_15_gram173_run0.bind (run row30129Orientation.signs 32 0x42b864b5b265b165b2846154658261526451425161ba64b842b8a6b5ba85a685b185b265b19486b26582b482b56281526152b265b284215486b2658242b8b265b28486b26582b5624251b265b284)) = box30129_15_gram173_run32 := by decide +kernel

private def box30129_15_gram173_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram173_run32.bind (run row30129Orientation.signs 7 0x42b864b5b265b165b28461546582))).map Grid.toRows)
private def box30129_15_gram173_run64 : Option (Grid 12) := box30129_15_gram173_run64Rows.map Grid.ofRows
private theorem box30129_15_gram173_run64_eq : (box30129_15_gram173_run32.bind (run row30129Orientation.signs 7 0x42b864b5b265b165b28461546582)) = box30129_15_gram173_run64 := by decide +kernel

private theorem box30129_15_gram173_run : box30129_15_gram172_left.bind (run row30129Orientation.signs 71 0x42b864b5b265b165b2846154658261526451425161ba64b842b8a6b5ba85a685b185b265b19486b26582b482b56281526152b265b284215486b2658242b8b265b28486b26582b5624251b265b284215486b2a6826582425142b8b265215486b26582b562b28486b2425142b8b2656582b5622194b28486b242b8b28442512194425142b886b5b2a5ba85b485a285) = box30129_15_gram173_run64 :=
  run_from_eq row30129Orientation.signs 32 39 0x42b864b5b265b165b2846154658261526451425161ba64b842b8a6b5ba85a685b185b265b19486b26582b482b56281526152b265b284215486b2658242b8b265b28486b26582b5624251b265b284215486b2a6826582425142b8b265215486b26582b562b28486b2425142b8b2656582b5622194b28486b242b8b28442512194425142b886b5b2a5ba85b485a285 box30129_15_gram173_run0_eq (run_from_eq row30129Orientation.signs 32 7 0x42b864b5b265b165b2846154658261526451425161ba64b842b8a6b5ba85a685b185b265b19486b26582b482b56281526152b265b284215486b2658242b8b265b28486b26582b5624251b265b284 box30129_15_gram173_run32_eq (box30129_15_gram173_run64_eq))

private def box30129_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram173_run64 0 0 4 5 (138165150853548) false).map Grid.toRows)
private def box30129_15_gram173_left : Option (Grid 12) := box30129_15_gram173_leftRows.map Grid.ofRows
private theorem box30129_15_gram173_left_eq : splitChild? row30129Orientation.signs box30129_15_gram173_run64 0 0 4 5 (138165150853548) false = box30129_15_gram173_left := by decide +kernel

private def box30129_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram173_run64 0 0 4 5 (138165150853548) true).map Grid.toRows)
private def box30129_15_gram173_right : Option (Grid 12) := box30129_15_gram173_rightRows.map Grid.ofRows
private theorem box30129_15_gram173_right_eq : splitChild? row30129Orientation.signs box30129_15_gram173_run64 0 0 4 5 (138165150853548) true = box30129_15_gram173_right := by decide +kernel

private def box30129_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram173_left.bind (run row30129Orientation.signs 3 0xb842b4514251))).map Grid.toRows)
private def box30129_15_gram174_run0 : Option (Grid 12) := box30129_15_gram174_run0Rows.map Grid.ofRows
private theorem box30129_15_gram174_run0_eq : (box30129_15_gram173_left.bind (run row30129Orientation.signs 3 0xb842b4514251)) = box30129_15_gram174_run0 := by decide +kernel

private theorem box30129_15_gram174_run : box30129_15_gram173_left.bind (run row30129Orientation.signs 3 0xb842b4514251) = box30129_15_gram174_run0 :=
  box30129_15_gram174_run0_eq

def box30129_15_gram174 : Tree 12 := .close 3 0xb842b4514251
private theorem box30129_15_gram174_checked : box30129_15_gram174.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram173_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram174_run (by decide +kernel)

private def box30129_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram173_right.bind (run row30129Orientation.signs 5 0xb56464b2b45164514251))).map Grid.toRows)
private def box30129_15_gram175_run0 : Option (Grid 12) := box30129_15_gram175_run0Rows.map Grid.ofRows
private theorem box30129_15_gram175_run0_eq : (box30129_15_gram173_right.bind (run row30129Orientation.signs 5 0xb56464b2b45164514251)) = box30129_15_gram175_run0 := by decide +kernel

private theorem box30129_15_gram175_run : box30129_15_gram173_right.bind (run row30129Orientation.signs 5 0xb56464b2b45164514251) = box30129_15_gram175_run0 :=
  box30129_15_gram175_run0_eq

def box30129_15_gram175 : Tree 12 := .close 5 0xb56464b2b45164514251
private theorem box30129_15_gram175_checked : box30129_15_gram175.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram173_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram175_run (by decide +kernel)

def box30129_15_gram173 : Tree 12 := .split 71 0x42b864b5b265b165b2846154658261526451425161ba64b842b8a6b5ba85a685b185b265b19486b26582b482b56281526152b265b284215486b2658242b8b265b28486b26582b5624251b265b284215486b2a6826582425142b8b265215486b26582b562b28486b2425142b8b2656582b5622194b28486b242b8b28442512194425142b886b5b2a5ba85b485a285 4 5 (138165150853548) box30129_15_gram174 box30129_15_gram175
private theorem box30129_15_gram173_checked : box30129_15_gram173.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram172_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram173_run box30129_15_gram173_left_eq box30129_15_gram173_right_eq box30129_15_gram174_checked box30129_15_gram175_checked

private def box30129_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram172_right.bind (run row30129Orientation.signs 32 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b886b564b5b265b284b18421546582b482b562b0628152b052605250424251405164b842b886b5b265b284215465825042425142b886b5b2656582b562b284215486b242b8b265b2846582b451425142b886b5b185b2652194b18465828152425142b886b5b26521946582425142b886b5b26581a4658286b5a485b28565828652))).map Grid.toRows)
private def box30129_15_gram176_run0 : Option (Grid 12) := box30129_15_gram176_run0Rows.map Grid.ofRows
private theorem box30129_15_gram176_run0_eq : (box30129_15_gram172_right.bind (run row30129Orientation.signs 32 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b886b564b5b265b284b18421546582b482b562b0628152b052605250424251405164b842b886b5b265b284215465825042425142b886b5b2656582b562b284215486b242b8b265b2846582b451425142b886b5b185b2652194b18465828152425142b886b5b26521946582425142b886b5b26581a4658286b5a485b28565828652)) = box30129_15_gram176_run0 := by decide +kernel

private def box30129_15_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram176_run0.bind (run row30129Orientation.signs 32 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b886b564b5b265b284b18421546582b482b562b0628152b052605250424251405164b842b886b5b265b284215465825042425142b886b5b2656582b562b2842154))).map Grid.toRows)
private def box30129_15_gram176_run32 : Option (Grid 12) := box30129_15_gram176_run32Rows.map Grid.ofRows
private theorem box30129_15_gram176_run32_eq : (box30129_15_gram176_run0.bind (run row30129Orientation.signs 32 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b886b564b5b265b284b18421546582b482b562b0628152b052605250424251405164b842b886b5b265b284215465825042425142b886b5b2656582b562b2842154)) = box30129_15_gram176_run32 := by decide +kernel

private def box30129_15_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram176_run32.bind (run row30129Orientation.signs 28 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b8))).map Grid.toRows)
private def box30129_15_gram176_run64 : Option (Grid 12) := box30129_15_gram176_run64Rows.map Grid.ofRows
private theorem box30129_15_gram176_run64_eq : (box30129_15_gram176_run32.bind (run row30129Orientation.signs 28 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b8)) = box30129_15_gram176_run64 := by decide +kernel

private theorem box30129_15_gram176_run : box30129_15_gram172_right.bind (run row30129Orientation.signs 92 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b886b564b5b265b284b18421546582b482b562b0628152b052605250424251405164b842b886b5b265b284215465825042425142b886b5b2656582b562b284215486b242b8b265b2846582b451425142b886b5b185b2652194b18465828152425142b886b5b26521946582425142b886b5b26581a4658286b5a485b28565828652) = box30129_15_gram176_run64 :=
  run_from_eq row30129Orientation.signs 32 60 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b886b564b5b265b284b18421546582b482b562b0628152b052605250424251405164b842b886b5b265b284215465825042425142b886b5b2656582b562b284215486b242b8b265b2846582b451425142b886b5b185b2652194b18465828152425142b886b5b26521946582425142b886b5b26581a4658286b5a485b28565828652 box30129_15_gram176_run0_eq (run_from_eq row30129Orientation.signs 32 28 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b886b564b5b265b284b18421546582b482b562b0628152b052605250424251405164b842b886b5b265b284215465825042425142b886b5b2656582b562b2842154 box30129_15_gram176_run32_eq (box30129_15_gram176_run64_eq))

def box30129_15_gram176 : Tree 12 := .close 92 0x2064406240526042645142514051504121b0612042b864b56085b265b284215450b26582b482b562b0624062b0528052605250b1425142b886b564b5b265b284b18421546582b482b562b0628152b052605250424251405164b842b886b5b265b284215465825042425142b886b5b2656582b562b284215486b242b8b265b2846582b451425142b886b5b185b2652194b18465828152425142b886b5b26521946582425142b886b5b26581a4658286b5a485b28565828652
private theorem box30129_15_gram176_checked : box30129_15_gram176.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram176_run (by decide +kernel)

def box30129_15_gram172 : Tree 12 := .split 6 0x21944251219442b8b2656582 5 8 (-58796253506730) box30129_15_gram173 box30129_15_gram176
private theorem box30129_15_gram172_checked : box30129_15_gram172.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram162_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram172_run box30129_15_gram172_left_eq box30129_15_gram172_right_eq box30129_15_gram173_checked box30129_15_gram176_checked

def box30129_15_gram162 : Tree 12 := .split 2 0x91544251 2 8 (-108850583747741) box30129_15_gram163 box30129_15_gram172
private theorem box30129_15_gram162_checked : box30129_15_gram162.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram162_run box30129_15_gram162_left_eq box30129_15_gram162_right_eq box30129_15_gram163_checked box30129_15_gram172_checked

private def box30129_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram161_right.bind (run row30129Orientation.signs 2 0xb48575a4))).map Grid.toRows)
private def box30129_15_gram177_run0 : Option (Grid 12) := box30129_15_gram177_run0Rows.map Grid.ofRows
private theorem box30129_15_gram177_run0_eq : (box30129_15_gram161_right.bind (run row30129Orientation.signs 2 0xb48575a4)) = box30129_15_gram177_run0 := by decide +kernel

private theorem box30129_15_gram177_run : box30129_15_gram161_right.bind (run row30129Orientation.signs 2 0xb48575a4) = box30129_15_gram177_run0 :=
  box30129_15_gram177_run0_eq

private def box30129_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram177_run0 0 0 2 8 (-108850583747741) false).map Grid.toRows)
private def box30129_15_gram177_left : Option (Grid 12) := box30129_15_gram177_leftRows.map Grid.ofRows
private theorem box30129_15_gram177_left_eq : splitChild? row30129Orientation.signs box30129_15_gram177_run0 0 0 2 8 (-108850583747741) false = box30129_15_gram177_left := by decide +kernel

private def box30129_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram177_run0 0 0 2 8 (-108850583747741) true).map Grid.toRows)
private def box30129_15_gram177_right : Option (Grid 12) := box30129_15_gram177_rightRows.map Grid.ofRows
private theorem box30129_15_gram177_right_eq : splitChild? row30129Orientation.signs box30129_15_gram177_run0 0 0 2 8 (-108850583747741) true = box30129_15_gram177_right := by decide +kernel

private theorem box30129_15_gram178_run : box30129_15_gram177_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram177_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram177_left

private def box30129_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram177_left 0 0 5 8 (-58325896544593) false).map Grid.toRows)
private def box30129_15_gram178_left : Option (Grid 12) := box30129_15_gram178_leftRows.map Grid.ofRows
private theorem box30129_15_gram178_left_eq : splitChild? row30129Orientation.signs box30129_15_gram177_left 0 0 5 8 (-58325896544593) false = box30129_15_gram178_left := by decide +kernel

private def box30129_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram177_left 0 0 5 8 (-58325896544593) true).map Grid.toRows)
private def box30129_15_gram178_right : Option (Grid 12) := box30129_15_gram178_rightRows.map Grid.ofRows
private theorem box30129_15_gram178_right_eq : splitChild? row30129Orientation.signs box30129_15_gram177_left 0 0 5 8 (-58325896544593) true = box30129_15_gram178_right := by decide +kernel

private def box30129_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram178_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram179_run0 : Option (Grid 12) := box30129_15_gram179_run0Rows.map Grid.ofRows
private theorem box30129_15_gram179_run0_eq : (box30129_15_gram178_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram179_run0 := by decide +kernel

private theorem box30129_15_gram179_run : box30129_15_gram178_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram179_run0 :=
  box30129_15_gram179_run0_eq

def box30129_15_gram179 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram179_checked : box30129_15_gram179.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram178_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram179_run (by decide +kernel)

private def box30129_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram178_right.bind (run row30129Orientation.signs 32 0x64b842b886b56085b265217465825082806286528052504142b886b56085b26565828062865280524051504186b56085658286b56582865280524051504186b571a46582806286b572a5a485b285a28565828652))).map Grid.toRows)
private def box30129_15_gram180_run0 : Option (Grid 12) := box30129_15_gram180_run0Rows.map Grid.ofRows
private theorem box30129_15_gram180_run0_eq : (box30129_15_gram178_right.bind (run row30129Orientation.signs 32 0x64b842b886b56085b265217465825082806286528052504142b886b56085b26565828062865280524051504186b56085658286b56582865280524051504186b571a46582806286b572a5a485b285a28565828652)) = box30129_15_gram180_run0 := by decide +kernel

private def box30129_15_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram180_run0.bind (run row30129Orientation.signs 10 0x64b842b886b56085b26521746582508280628652))).map Grid.toRows)
private def box30129_15_gram180_run32 : Option (Grid 12) := box30129_15_gram180_run32Rows.map Grid.ofRows
private theorem box30129_15_gram180_run32_eq : (box30129_15_gram180_run0.bind (run row30129Orientation.signs 10 0x64b842b886b56085b26521746582508280628652)) = box30129_15_gram180_run32 := by decide +kernel

private theorem box30129_15_gram180_run : box30129_15_gram178_right.bind (run row30129Orientation.signs 42 0x64b842b886b56085b265217465825082806286528052504142b886b56085b26565828062865280524051504186b56085658286b56582865280524051504186b571a46582806286b572a5a485b285a28565828652) = box30129_15_gram180_run32 :=
  run_from_eq row30129Orientation.signs 32 10 0x64b842b886b56085b265217465825082806286528052504142b886b56085b26565828062865280524051504186b56085658286b56582865280524051504186b571a46582806286b572a5a485b285a28565828652 box30129_15_gram180_run0_eq (box30129_15_gram180_run32_eq)

private def box30129_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram180_run32 0 0 4 5 (179929657764210) false).map Grid.toRows)
private def box30129_15_gram180_left : Option (Grid 12) := box30129_15_gram180_leftRows.map Grid.ofRows
private theorem box30129_15_gram180_left_eq : splitChild? row30129Orientation.signs box30129_15_gram180_run32 0 0 4 5 (179929657764210) false = box30129_15_gram180_left := by decide +kernel

private def box30129_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram180_run32 0 0 4 5 (179929657764210) true).map Grid.toRows)
private def box30129_15_gram180_right : Option (Grid 12) := box30129_15_gram180_rightRows.map Grid.ofRows
private theorem box30129_15_gram180_right_eq : splitChild? row30129Orientation.signs box30129_15_gram180_run32 0 0 4 5 (179929657764210) true = box30129_15_gram180_right := by decide +kernel

private def box30129_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram180_left.bind (run row30129Orientation.signs 19 0x64516150612064b8608521945082806280524251504186b52194915465824062865242514051))).map Grid.toRows)
private def box30129_15_gram181_run0 : Option (Grid 12) := box30129_15_gram181_run0Rows.map Grid.ofRows
private theorem box30129_15_gram181_run0_eq : (box30129_15_gram180_left.bind (run row30129Orientation.signs 19 0x64516150612064b8608521945082806280524251504186b52194915465824062865242514051)) = box30129_15_gram181_run0 := by decide +kernel

private theorem box30129_15_gram181_run : box30129_15_gram180_left.bind (run row30129Orientation.signs 19 0x64516150612064b8608521945082806280524251504186b52194915465824062865242514051) = box30129_15_gram181_run0 :=
  box30129_15_gram181_run0_eq

def box30129_15_gram181 : Tree 12 := .close 19 0x64516150612064b8608521945082806280524251504186b52194915465824062865242514051
private theorem box30129_15_gram181_checked : box30129_15_gram181.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram180_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram181_run (by decide +kernel)

private def box30129_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram180_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram182_run0 : Option (Grid 12) := box30129_15_gram182_run0Rows.map Grid.ofRows
private theorem box30129_15_gram182_run0_eq : (box30129_15_gram180_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram182_run0 := by decide +kernel

private theorem box30129_15_gram182_run : box30129_15_gram180_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram182_run0 :=
  box30129_15_gram182_run0_eq

def box30129_15_gram182 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram182_checked : box30129_15_gram182.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram180_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram182_run (by decide +kernel)

def box30129_15_gram180 : Tree 12 := .split 42 0x64b842b886b56085b265217465825082806286528052504142b886b56085b26565828062865280524051504186b56085658286b56582865280524051504186b571a46582806286b572a5a485b285a28565828652 4 5 (179929657764210) box30129_15_gram181 box30129_15_gram182
private theorem box30129_15_gram180_checked : box30129_15_gram180.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram178_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram180_run box30129_15_gram180_left_eq box30129_15_gram180_right_eq box30129_15_gram181_checked box30129_15_gram182_checked

def box30129_15_gram178 : Tree 12 := .split 0 0x0 5 8 (-58325896544593) box30129_15_gram179 box30129_15_gram180
private theorem box30129_15_gram178_checked : box30129_15_gram178.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram177_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram178_run box30129_15_gram178_left_eq box30129_15_gram178_right_eq box30129_15_gram179_checked box30129_15_gram180_checked

private theorem box30129_15_gram183_run : box30129_15_gram177_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram177_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram177_right

private def box30129_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram177_right 0 0 5 8 (-58325896544593) false).map Grid.toRows)
private def box30129_15_gram183_left : Option (Grid 12) := box30129_15_gram183_leftRows.map Grid.ofRows
private theorem box30129_15_gram183_left_eq : splitChild? row30129Orientation.signs box30129_15_gram177_right 0 0 5 8 (-58325896544593) false = box30129_15_gram183_left := by decide +kernel

private def box30129_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram177_right 0 0 5 8 (-58325896544593) true).map Grid.toRows)
private def box30129_15_gram183_right : Option (Grid 12) := box30129_15_gram183_rightRows.map Grid.ofRows
private theorem box30129_15_gram183_right_eq : splitChild? row30129Orientation.signs box30129_15_gram177_right 0 0 5 8 (-58325896544593) true = box30129_15_gram183_right := by decide +kernel

private def box30129_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram183_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram184_run0 : Option (Grid 12) := box30129_15_gram184_run0Rows.map Grid.ofRows
private theorem box30129_15_gram184_run0_eq : (box30129_15_gram183_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram184_run0 := by decide +kernel

private theorem box30129_15_gram184_run : box30129_15_gram183_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram184_run0 :=
  box30129_15_gram184_run0_eq

def box30129_15_gram184 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram184_checked : box30129_15_gram184.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram183_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram184_run (by decide +kernel)

private def box30129_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram183_right.bind (run row30129Orientation.signs 22 0x42b8b2652174658242b886b5b265658286b5658286b581a471a4658286b572a5ba85a485b285a28565828652))).map Grid.toRows)
private def box30129_15_gram185_run0 : Option (Grid 12) := box30129_15_gram185_run0Rows.map Grid.ofRows
private theorem box30129_15_gram185_run0_eq : (box30129_15_gram183_right.bind (run row30129Orientation.signs 22 0x42b8b2652174658242b886b5b265658286b5658286b581a471a4658286b572a5ba85a485b285a28565828652)) = box30129_15_gram185_run0 := by decide +kernel

private theorem box30129_15_gram185_run : box30129_15_gram183_right.bind (run row30129Orientation.signs 22 0x42b8b2652174658242b886b5b265658286b5658286b581a471a4658286b572a5ba85a485b285a28565828652) = box30129_15_gram185_run0 :=
  box30129_15_gram185_run0_eq

private def box30129_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram185_run0 0 0 4 5 (179929657764210) false).map Grid.toRows)
private def box30129_15_gram185_left : Option (Grid 12) := box30129_15_gram185_leftRows.map Grid.ofRows
private theorem box30129_15_gram185_left_eq : splitChild? row30129Orientation.signs box30129_15_gram185_run0 0 0 4 5 (179929657764210) false = box30129_15_gram185_left := by decide +kernel

private def box30129_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram185_run0 0 0 4 5 (179929657764210) true).map Grid.toRows)
private def box30129_15_gram185_right : Option (Grid 12) := box30129_15_gram185_rightRows.map Grid.ofRows
private theorem box30129_15_gram185_right_eq : splitChild? row30129Orientation.signs box30129_15_gram185_run0 0 0 4 5 (179929657764210) true = box30129_15_gram185_right := by decide +kernel

private def box30129_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram185_left.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b842b886b56085b265b284b054a6826582b06280526052504250b142514051504142b886b5b1852185b26581a4b0a4b284b0846582b0628062a652815280526052a042504242514051504142b886b5a1952185b26581a4b284a954a2546582a052504242514051504186b5a195a4852185b1942194a95491548152425140515041))).map Grid.toRows)
private def box30129_15_gram186_run0 : Option (Grid 12) := box30129_15_gram186_run0Rows.map Grid.ofRows
private theorem box30129_15_gram186_run0_eq : (box30129_15_gram185_left.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b842b886b56085b265b284b054a6826582b06280526052504250b142514051504142b886b5b1852185b26581a4b0a4b284b0846582b0628062a652815280526052a042504242514051504142b886b5a1952185b26581a4b284a954a2546582a052504242514051504186b5a195a4852185b1942194a95491548152425140515041)) = box30129_15_gram186_run0 := by decide +kernel

private def box30129_15_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram186_run0.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b842b886b56085b265b284b054a6826582b06280526052504250b142514051504142b886b5b1852185b26581a4b0a4b284b0846582b0628062a652815280526052))).map Grid.toRows)
private def box30129_15_gram186_run32 : Option (Grid 12) := box30129_15_gram186_run32Rows.map Grid.ofRows
private theorem box30129_15_gram186_run32_eq : (box30129_15_gram186_run0.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b842b886b56085b265b284b054a6826582b06280526052504250b142514051504142b886b5b1852185b26581a4b0a4b284b0846582b0628062a652815280526052)) = box30129_15_gram186_run32 := by decide +kernel

private def box30129_15_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram186_run32.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b8))).map Grid.toRows)
private def box30129_15_gram186_run64 : Option (Grid 12) := box30129_15_gram186_run64Rows.map Grid.ofRows
private theorem box30129_15_gram186_run64_eq : (box30129_15_gram186_run32.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b8)) = box30129_15_gram186_run64 := by decide +kernel

private def box30129_15_gram186_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram186_run64.bind (run row30129Orientation.signs 5 0x81b661b5b16586546154))).map Grid.toRows)
private def box30129_15_gram186_run96 : Option (Grid 12) := box30129_15_gram186_run96Rows.map Grid.ofRows
private theorem box30129_15_gram186_run96_eq : (box30129_15_gram186_run64.bind (run row30129Orientation.signs 5 0x81b661b5b16586546154)) = box30129_15_gram186_run96 := by decide +kernel

private theorem box30129_15_gram186_run : box30129_15_gram185_left.bind (run row30129Orientation.signs 101 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b842b886b56085b265b284b054a6826582b06280526052504250b142514051504142b886b5b1852185b26581a4b0a4b284b0846582b0628062a652815280526052a042504242514051504142b886b5a1952185b26581a4b284a954a2546582a052504242514051504186b5a195a4852185b1942194a95491548152425140515041) = box30129_15_gram186_run96 :=
  run_from_eq row30129Orientation.signs 32 69 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b842b886b56085b265b284b054a6826582b06280526052504250b142514051504142b886b5b1852185b26581a4b0a4b284b0846582b0628062a652815280526052a042504242514051504142b886b5a1952185b26581a4b284a954a2546582a052504242514051504186b5a195a4852185b1942194a95491548152425140515041 box30129_15_gram186_run0_eq (run_from_eq row30129Orientation.signs 32 37 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b842b886b56085b265b284b054a6826582b06280526052504250b142514051504142b886b5b1852185b26581a4b0a4b284b0846582b0628062a652815280526052 box30129_15_gram186_run32_eq (run_from_eq row30129Orientation.signs 32 5 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b8 box30129_15_gram186_run64_eq (box30129_15_gram186_run96_eq)))

def box30129_15_gram186 : Tree 12 := .close 101 0x81b661b5b16586546154658286b16451b120612064b886546154b054b06240526042504250b16451425140512150612042b8b085608561a4b2846184805250b1645142512150612064b842b886b56085b265b284b054a6826582b06280526052504250b142514051504142b886b5b1852185b26581a4b0a4b284b0846582b0628062a652815280526052a042504242514051504142b886b5a1952185b26581a4b284a954a2546582a052504242514051504186b5a195a4852185b1942194a95491548152425140515041
private theorem box30129_15_gram186_checked : box30129_15_gram186.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram185_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram186_run (by decide +kernel)

private def box30129_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram185_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram187_run0 : Option (Grid 12) := box30129_15_gram187_run0Rows.map Grid.ofRows
private theorem box30129_15_gram187_run0_eq : (box30129_15_gram185_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram187_run0 := by decide +kernel

private theorem box30129_15_gram187_run : box30129_15_gram185_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram187_run0 :=
  box30129_15_gram187_run0_eq

def box30129_15_gram187 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram187_checked : box30129_15_gram187.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram185_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram187_run (by decide +kernel)

def box30129_15_gram185 : Tree 12 := .split 22 0x42b8b2652174658242b886b5b265658286b5658286b581a471a4658286b572a5ba85a485b285a28565828652 4 5 (179929657764210) box30129_15_gram186 box30129_15_gram187
private theorem box30129_15_gram185_checked : box30129_15_gram185.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram183_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram185_run box30129_15_gram185_left_eq box30129_15_gram185_right_eq box30129_15_gram186_checked box30129_15_gram187_checked

def box30129_15_gram183 : Tree 12 := .split 0 0x0 5 8 (-58325896544593) box30129_15_gram184 box30129_15_gram185
private theorem box30129_15_gram183_checked : box30129_15_gram183.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram177_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram183_run box30129_15_gram183_left_eq box30129_15_gram183_right_eq box30129_15_gram184_checked box30129_15_gram185_checked

def box30129_15_gram177 : Tree 12 := .split 2 0xb48575a4 2 8 (-108850583747741) box30129_15_gram178 box30129_15_gram183
private theorem box30129_15_gram177_checked : box30129_15_gram177.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram177_run box30129_15_gram177_left_eq box30129_15_gram177_right_eq box30129_15_gram178_checked box30129_15_gram183_checked

def box30129_15_gram161 : Tree 12 := .split 0 0x0 4 5 (159047404308879) box30129_15_gram162 box30129_15_gram177
private theorem box30129_15_gram161_checked : box30129_15_gram161.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram159_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram161_run box30129_15_gram161_left_eq box30129_15_gram161_right_eq box30129_15_gram162_checked box30129_15_gram177_checked

def box30129_15_gram159 : Tree 12 := .split 0 0x0 5 8 (-87716135059858) box30129_15_gram160 box30129_15_gram161
theorem box30129_15_gram159_checked : box30129_15_gram159.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram133_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram159_run box30129_15_gram159_left_eq box30129_15_gram159_right_eq box30129_15_gram160_checked box30129_15_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
