module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_13_gram102_run : box30129_13_gram82_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram82_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram82_right

private def box30129_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram82_right 0 0 4 5 (74447340409643) false).map Grid.toRows)
private def box30129_13_gram102_left : Option (Grid 12) := box30129_13_gram102_leftRows.map Grid.ofRows
private theorem box30129_13_gram102_left_eq : splitChild? row30129Orientation.signs box30129_13_gram82_right 0 0 4 5 (74447340409643) false = box30129_13_gram102_left := by decide +kernel

private def box30129_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram82_right 0 0 4 5 (74447340409643) true).map Grid.toRows)
private def box30129_13_gram102_right : Option (Grid 12) := box30129_13_gram102_rightRows.map Grid.ofRows
private theorem box30129_13_gram102_right_eq : splitChild? row30129Orientation.signs box30129_13_gram82_right 0 0 4 5 (74447340409643) true = box30129_13_gram102_right := by decide +kernel

private def box30129_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram102_left.bind (run row30129Orientation.signs 15 0xb087b7548754549174b9b487b784b754875491545491b495b48575949154))).map Grid.toRows)
private def box30129_13_gram103_run0 : Option (Grid 12) := box30129_13_gram103_run0Rows.map Grid.ofRows
private theorem box30129_13_gram103_run0_eq : (box30129_13_gram102_left.bind (run row30129Orientation.signs 15 0xb087b7548754549174b9b487b784b754875491545491b495b48575949154)) = box30129_13_gram103_run0 := by decide +kernel

private theorem box30129_13_gram103_run : box30129_13_gram102_left.bind (run row30129Orientation.signs 15 0xb087b7548754549174b9b487b784b754875491545491b495b48575949154) = box30129_13_gram103_run0 :=
  box30129_13_gram103_run0_eq

def box30129_13_gram103 : Tree 12 := .close 15 0xb087b7548754549174b9b487b784b754875491545491b495b48575949154
private theorem box30129_13_gram103_checked : box30129_13_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram103_run (by decide +kernel)

private def box30129_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram102_right.bind (run row30129Orientation.signs 3 0xb48575a49154))).map Grid.toRows)
private def box30129_13_gram104_run0 : Option (Grid 12) := box30129_13_gram104_run0Rows.map Grid.ofRows
private theorem box30129_13_gram104_run0_eq : (box30129_13_gram102_right.bind (run row30129Orientation.signs 3 0xb48575a49154)) = box30129_13_gram104_run0 := by decide +kernel

private theorem box30129_13_gram104_run : box30129_13_gram102_right.bind (run row30129Orientation.signs 3 0xb48575a49154) = box30129_13_gram104_run0 :=
  box30129_13_gram104_run0_eq

private def box30129_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram104_run0 0 0 2 8 (-105525440703542) false).map Grid.toRows)
private def box30129_13_gram104_left : Option (Grid 12) := box30129_13_gram104_leftRows.map Grid.ofRows
private theorem box30129_13_gram104_left_eq : splitChild? row30129Orientation.signs box30129_13_gram104_run0 0 0 2 8 (-105525440703542) false = box30129_13_gram104_left := by decide +kernel

private def box30129_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram104_run0 0 0 2 8 (-105525440703542) true).map Grid.toRows)
private def box30129_13_gram104_right : Option (Grid 12) := box30129_13_gram104_rightRows.map Grid.ofRows
private theorem box30129_13_gram104_right_eq : splitChild? row30129Orientation.signs box30129_13_gram104_run0 0 0 2 8 (-105525440703542) true = box30129_13_gram104_right := by decide +kernel

private def box30129_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram104_left.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_13_gram105_run0 : Option (Grid 12) := box30129_13_gram105_run0Rows.map Grid.ofRows
private theorem box30129_13_gram105_run0_eq : (box30129_13_gram104_left.bind (run row30129Orientation.signs 1 0x8652)) = box30129_13_gram105_run0 := by decide +kernel

private theorem box30129_13_gram105_run : box30129_13_gram104_left.bind (run row30129Orientation.signs 1 0x8652) = box30129_13_gram105_run0 :=
  box30129_13_gram105_run0_eq

private def box30129_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram105_run0 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram105_left : Option (Grid 12) := box30129_13_gram105_leftRows.map Grid.ofRows
private theorem box30129_13_gram105_left_eq : splitChild? row30129Orientation.signs box30129_13_gram105_run0 0 0 5 8 (-57123958304348) false = box30129_13_gram105_left := by decide +kernel

private def box30129_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram105_run0 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram105_right : Option (Grid 12) := box30129_13_gram105_rightRows.map Grid.ofRows
private theorem box30129_13_gram105_right_eq : splitChild? row30129Orientation.signs box30129_13_gram105_run0 0 0 5 8 (-57123958304348) true = box30129_13_gram105_right := by decide +kernel

private def box30129_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram105_left.bind (run row30129Orientation.signs 14 0x42b8b2652194658242b886b5658286b5ba85b485b285a285b2656582))).map Grid.toRows)
private def box30129_13_gram106_run0 : Option (Grid 12) := box30129_13_gram106_run0Rows.map Grid.ofRows
private theorem box30129_13_gram106_run0_eq : (box30129_13_gram105_left.bind (run row30129Orientation.signs 14 0x42b8b2652194658242b886b5658286b5ba85b485b285a285b2656582)) = box30129_13_gram106_run0 := by decide +kernel

private theorem box30129_13_gram106_run : box30129_13_gram105_left.bind (run row30129Orientation.signs 14 0x42b8b2652194658242b886b5658286b5ba85b485b285a285b2656582) = box30129_13_gram106_run0 :=
  box30129_13_gram106_run0_eq

private def box30129_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram106_run0 0 0 4 5 (95829129543431) false).map Grid.toRows)
private def box30129_13_gram106_left : Option (Grid 12) := box30129_13_gram106_leftRows.map Grid.ofRows
private theorem box30129_13_gram106_left_eq : splitChild? row30129Orientation.signs box30129_13_gram106_run0 0 0 4 5 (95829129543431) false = box30129_13_gram106_left := by decide +kernel

private def box30129_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram106_run0 0 0 4 5 (95829129543431) true).map Grid.toRows)
private def box30129_13_gram106_right : Option (Grid 12) := box30129_13_gram106_rightRows.map Grid.ofRows
private theorem box30129_13_gram106_right_eq : splitChild? row30129Orientation.signs box30129_13_gram106_run0 0 0 4 5 (95829129543431) true = box30129_13_gram106_right := by decide +kernel

private def box30129_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram106_left.bind (run row30129Orientation.signs 5 0x502186b5215442854251))).map Grid.toRows)
private def box30129_13_gram107_run0 : Option (Grid 12) := box30129_13_gram107_run0Rows.map Grid.ofRows
private theorem box30129_13_gram107_run0_eq : (box30129_13_gram106_left.bind (run row30129Orientation.signs 5 0x502186b5215442854251)) = box30129_13_gram107_run0 := by decide +kernel

private theorem box30129_13_gram107_run : box30129_13_gram106_left.bind (run row30129Orientation.signs 5 0x502186b5215442854251) = box30129_13_gram107_run0 :=
  box30129_13_gram107_run0_eq

private def box30129_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram107_run0 0 0 2 8 (-122764531558881) false).map Grid.toRows)
private def box30129_13_gram107_left : Option (Grid 12) := box30129_13_gram107_leftRows.map Grid.ofRows
private theorem box30129_13_gram107_left_eq : splitChild? row30129Orientation.signs box30129_13_gram107_run0 0 0 2 8 (-122764531558881) false = box30129_13_gram107_left := by decide +kernel

private def box30129_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram107_run0 0 0 2 8 (-122764531558881) true).map Grid.toRows)
private def box30129_13_gram107_right : Option (Grid 12) := box30129_13_gram107_rightRows.map Grid.ofRows
private theorem box30129_13_gram107_right_eq : splitChild? row30129Orientation.signs box30129_13_gram107_run0 0 0 2 8 (-122764531558881) true = box30129_13_gram107_right := by decide +kernel

private def box30129_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram107_left.bind (run row30129Orientation.signs 32 0x6073604240717041712071956485756470636582648240626052764240816451504161ba42b886b5ba85b4856485b26572a4b294b184725465824062a6528652a452815261526052854264b886b572a5b4856485a2854285b185a6826582865280528542))).map Grid.toRows)
private def box30129_13_gram108_run0 : Option (Grid 12) := box30129_13_gram108_run0Rows.map Grid.ofRows
private theorem box30129_13_gram108_run0_eq : (box30129_13_gram107_left.bind (run row30129Orientation.signs 32 0x6073604240717041712071956485756470636582648240626052764240816451504161ba42b886b5ba85b4856485b26572a4b294b184725465824062a6528652a452815261526052854264b886b572a5b4856485a2854285b185a6826582865280528542)) = box30129_13_gram108_run0 := by decide +kernel

private def box30129_13_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram108_run0.bind (run row30129Orientation.signs 18 0x6073604240717041712071956485756470636582648240626052764240816451504161ba))).map Grid.toRows)
private def box30129_13_gram108_run32 : Option (Grid 12) := box30129_13_gram108_run32Rows.map Grid.ofRows
private theorem box30129_13_gram108_run32_eq : (box30129_13_gram108_run0.bind (run row30129Orientation.signs 18 0x6073604240717041712071956485756470636582648240626052764240816451504161ba)) = box30129_13_gram108_run32 := by decide +kernel

private theorem box30129_13_gram108_run : box30129_13_gram107_left.bind (run row30129Orientation.signs 50 0x6073604240717041712071956485756470636582648240626052764240816451504161ba42b886b5ba85b4856485b26572a4b294b184725465824062a6528652a452815261526052854264b886b572a5b4856485a2854285b185a6826582865280528542) = box30129_13_gram108_run32 :=
  run_from_eq row30129Orientation.signs 32 18 0x6073604240717041712071956485756470636582648240626052764240816451504161ba42b886b5ba85b4856485b26572a4b294b184725465824062a6528652a452815261526052854264b886b572a5b4856485a2854285b185a6826582865280528542 box30129_13_gram108_run0_eq (box30129_13_gram108_run32_eq)

def box30129_13_gram108 : Tree 12 := .close 50 0x6073604240717041712071956485756470636582648240626052764240816451504161ba42b886b5ba85b4856485b26572a4b294b184725465824062a6528652a452815261526052854264b886b572a5b4856485a2854285b185a6826582865280528542
private theorem box30129_13_gram108_checked : box30129_13_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram107_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram108_run (by decide +kernel)

private def box30129_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram107_right.bind (run row30129Orientation.signs 3 0x854242858542))).map Grid.toRows)
private def box30129_13_gram109_run0 : Option (Grid 12) := box30129_13_gram109_run0Rows.map Grid.ofRows
private theorem box30129_13_gram109_run0_eq : (box30129_13_gram107_right.bind (run row30129Orientation.signs 3 0x854242858542)) = box30129_13_gram109_run0 := by decide +kernel

private theorem box30129_13_gram109_run : box30129_13_gram107_right.bind (run row30129Orientation.signs 3 0x854242858542) = box30129_13_gram109_run0 :=
  box30129_13_gram109_run0_eq

def box30129_13_gram109 : Tree 12 := .close 3 0x854242858542
private theorem box30129_13_gram109_checked : box30129_13_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram109_run (by decide +kernel)

def box30129_13_gram107 : Tree 12 := .split 5 0x502186b5215442854251 2 8 (-122764531558881) box30129_13_gram108 box30129_13_gram109
private theorem box30129_13_gram107_checked : box30129_13_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram107_run box30129_13_gram107_left_eq box30129_13_gram107_right_eq box30129_13_gram108_checked box30129_13_gram109_checked

private def box30129_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram106_right.bind (run row30129Orientation.signs 32 0x614221944051502142b886b564b5b265b29421946582b49886b565826152984264b842b886b5b265658286b5658286b5658286b5658286b5b485985491544251))).map Grid.toRows)
private def box30129_13_gram110_run0 : Option (Grid 12) := box30129_13_gram110_run0Rows.map Grid.ofRows
private theorem box30129_13_gram110_run0_eq : (box30129_13_gram106_right.bind (run row30129Orientation.signs 32 0x614221944051502142b886b564b5b265b29421946582b49886b565826152984264b842b886b5b265658286b5658286b5658286b5658286b5b485985491544251)) = box30129_13_gram110_run0 := by decide +kernel

private theorem box30129_13_gram110_run : box30129_13_gram106_right.bind (run row30129Orientation.signs 32 0x614221944051502142b886b564b5b265b29421946582b49886b565826152984264b842b886b5b265658286b5658286b5658286b5658286b5b485985491544251) = box30129_13_gram110_run0 :=
  box30129_13_gram110_run0_eq

private def box30129_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram110_run0 0 0 2 8 (-122764531558881) false).map Grid.toRows)
private def box30129_13_gram110_left : Option (Grid 12) := box30129_13_gram110_leftRows.map Grid.ofRows
private theorem box30129_13_gram110_left_eq : splitChild? row30129Orientation.signs box30129_13_gram110_run0 0 0 2 8 (-122764531558881) false = box30129_13_gram110_left := by decide +kernel

private def box30129_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram110_run0 0 0 2 8 (-122764531558881) true).map Grid.toRows)
private def box30129_13_gram110_right : Option (Grid 12) := box30129_13_gram110_rightRows.map Grid.ofRows
private theorem box30129_13_gram110_right_eq : splitChild? row30129Orientation.signs box30129_13_gram110_run0 0 0 2 8 (-122764531558881) true = box30129_13_gram110_right := by decide +kernel

private def box30129_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram110_left.bind (run row30129Orientation.signs 32 0x509750b660b5b084756476549054705470636582508280624062805240528642604250b1b561645160514051904164b842b886b561b56085b265b165b194765461546582b482b562b062806286526152b052605286425042645161ba64b842b886b5a685b265b194b284a6826582b48286528052))).map Grid.toRows)
private def box30129_13_gram111_run0 : Option (Grid 12) := box30129_13_gram111_run0Rows.map Grid.ofRows
private theorem box30129_13_gram111_run0_eq : (box30129_13_gram110_left.bind (run row30129Orientation.signs 32 0x509750b660b5b084756476549054705470636582508280624062805240528642604250b1b561645160514051904164b842b886b561b56085b265b165b194765461546582b482b562b062806286526152b052605286425042645161ba64b842b886b5a685b265b194b284a6826582b48286528052)) = box30129_13_gram111_run0 := by decide +kernel

private def box30129_13_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram111_run0.bind (run row30129Orientation.signs 26 0x509750b660b5b084756476549054705470636582508280624062805240528642604250b1b561645160514051904164b842b886b5))).map Grid.toRows)
private def box30129_13_gram111_run32 : Option (Grid 12) := box30129_13_gram111_run32Rows.map Grid.ofRows
private theorem box30129_13_gram111_run32_eq : (box30129_13_gram111_run0.bind (run row30129Orientation.signs 26 0x509750b660b5b084756476549054705470636582508280624062805240528642604250b1b561645160514051904164b842b886b5)) = box30129_13_gram111_run32 := by decide +kernel

private theorem box30129_13_gram111_run : box30129_13_gram110_left.bind (run row30129Orientation.signs 58 0x509750b660b5b084756476549054705470636582508280624062805240528642604250b1b561645160514051904164b842b886b561b56085b265b165b194765461546582b482b562b062806286526152b052605286425042645161ba64b842b886b5a685b265b194b284a6826582b48286528052) = box30129_13_gram111_run32 :=
  run_from_eq row30129Orientation.signs 32 26 0x509750b660b5b084756476549054705470636582508280624062805240528642604250b1b561645160514051904164b842b886b561b56085b265b165b194765461546582b482b562b062806286526152b052605286425042645161ba64b842b886b5a685b265b194b284a6826582b48286528052 box30129_13_gram111_run0_eq (box30129_13_gram111_run32_eq)

def box30129_13_gram111 : Tree 12 := .close 58 0x509750b660b5b084756476549054705470636582508280624062805240528642604250b1b561645160514051904164b842b886b561b56085b265b165b194765461546582b482b562b062806286526152b052605286425042645161ba64b842b886b5a685b265b194b284a6826582b48286528052
private theorem box30129_13_gram111_checked : box30129_13_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram111_run (by decide +kernel)

private def box30129_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram110_right.bind (run row30129Orientation.signs 16 0x542142b821b5b265b2846582b562854242b886b5b265b594b194b2846582b482))).map Grid.toRows)
private def box30129_13_gram112_run0 : Option (Grid 12) := box30129_13_gram112_run0Rows.map Grid.ofRows
private theorem box30129_13_gram112_run0_eq : (box30129_13_gram110_right.bind (run row30129Orientation.signs 16 0x542142b821b5b265b2846582b562854242b886b5b265b594b194b2846582b482)) = box30129_13_gram112_run0 := by decide +kernel

private theorem box30129_13_gram112_run : box30129_13_gram110_right.bind (run row30129Orientation.signs 16 0x542142b821b5b265b2846582b562854242b886b5b265b594b194b2846582b482) = box30129_13_gram112_run0 :=
  box30129_13_gram112_run0_eq

def box30129_13_gram112 : Tree 12 := .close 16 0x542142b821b5b265b2846582b562854242b886b5b265b594b194b2846582b482
private theorem box30129_13_gram112_checked : box30129_13_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram112_run (by decide +kernel)

def box30129_13_gram110 : Tree 12 := .split 32 0x614221944051502142b886b564b5b265b29421946582b49886b565826152984264b842b886b5b265658286b5658286b5658286b5658286b5b485985491544251 2 8 (-122764531558881) box30129_13_gram111 box30129_13_gram112
private theorem box30129_13_gram110_checked : box30129_13_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram110_run box30129_13_gram110_left_eq box30129_13_gram110_right_eq box30129_13_gram111_checked box30129_13_gram112_checked

def box30129_13_gram106 : Tree 12 := .split 14 0x42b8b2652194658242b886b5658286b5ba85b485b285a285b2656582 4 5 (95829129543431) box30129_13_gram107 box30129_13_gram110
private theorem box30129_13_gram106_checked : box30129_13_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram106_run box30129_13_gram106_left_eq box30129_13_gram106_right_eq box30129_13_gram107_checked box30129_13_gram110_checked

private def box30129_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram105_right.bind (run row30129Orientation.signs 16 0x86b565828652b48786b52194b7546582865264b842b886b5b485b285b2656582))).map Grid.toRows)
private def box30129_13_gram113_run0 : Option (Grid 12) := box30129_13_gram113_run0Rows.map Grid.ofRows
private theorem box30129_13_gram113_run0_eq : (box30129_13_gram105_right.bind (run row30129Orientation.signs 16 0x86b565828652b48786b52194b7546582865264b842b886b5b485b285b2656582)) = box30129_13_gram113_run0 := by decide +kernel

private theorem box30129_13_gram113_run : box30129_13_gram105_right.bind (run row30129Orientation.signs 16 0x86b565828652b48786b52194b7546582865264b842b886b5b485b285b2656582) = box30129_13_gram113_run0 :=
  box30129_13_gram113_run0_eq

private def box30129_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram113_run0 0 0 4 5 (95829129543431) false).map Grid.toRows)
private def box30129_13_gram113_left : Option (Grid 12) := box30129_13_gram113_leftRows.map Grid.ofRows
private theorem box30129_13_gram113_left_eq : splitChild? row30129Orientation.signs box30129_13_gram113_run0 0 0 4 5 (95829129543431) false = box30129_13_gram113_left := by decide +kernel

private def box30129_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram113_run0 0 0 4 5 (95829129543431) true).map Grid.toRows)
private def box30129_13_gram113_right : Option (Grid 12) := box30129_13_gram113_rightRows.map Grid.ofRows
private theorem box30129_13_gram113_right_eq : splitChild? row30129Orientation.signs box30129_13_gram113_run0 0 0 4 5 (95829129543431) true = box30129_13_gram113_right := by decide +kernel

private def box30129_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram113_left.bind (run row30129Orientation.signs 14 0xb487748587b475b4b784b754875474b9b487b4857594b784b7548754))).map Grid.toRows)
private def box30129_13_gram114_run0 : Option (Grid 12) := box30129_13_gram114_run0Rows.map Grid.ofRows
private theorem box30129_13_gram114_run0_eq : (box30129_13_gram113_left.bind (run row30129Orientation.signs 14 0xb487748587b475b4b784b754875474b9b487b4857594b784b7548754)) = box30129_13_gram114_run0 := by decide +kernel

private theorem box30129_13_gram114_run : box30129_13_gram113_left.bind (run row30129Orientation.signs 14 0xb487748587b475b4b784b754875474b9b487b4857594b784b7548754) = box30129_13_gram114_run0 :=
  box30129_13_gram114_run0_eq

def box30129_13_gram114 : Tree 12 := .close 14 0xb487748587b475b4b784b754875474b9b487b4857594b784b7548754
private theorem box30129_13_gram114_checked : box30129_13_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram114_run (by decide +kernel)

private def box30129_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram113_right.bind (run row30129Orientation.signs 23 0x654164856185816581946582854261426485428598b42194615242b8b48786b5b2659854b7549154658286524251))).map Grid.toRows)
private def box30129_13_gram115_run0 : Option (Grid 12) := box30129_13_gram115_run0Rows.map Grid.ofRows
private theorem box30129_13_gram115_run0_eq : (box30129_13_gram113_right.bind (run row30129Orientation.signs 23 0x654164856185816581946582854261426485428598b42194615242b8b48786b5b2659854b7549154658286524251)) = box30129_13_gram115_run0 := by decide +kernel

private theorem box30129_13_gram115_run : box30129_13_gram113_right.bind (run row30129Orientation.signs 23 0x654164856185816581946582854261426485428598b42194615242b8b48786b5b2659854b7549154658286524251) = box30129_13_gram115_run0 :=
  box30129_13_gram115_run0_eq

def box30129_13_gram115 : Tree 12 := .close 23 0x654164856185816581946582854261426485428598b42194615242b8b48786b5b2659854b7549154658286524251
private theorem box30129_13_gram115_checked : box30129_13_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram113_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram115_run (by decide +kernel)

def box30129_13_gram113 : Tree 12 := .split 16 0x86b565828652b48786b52194b7546582865264b842b886b5b485b285b2656582 4 5 (95829129543431) box30129_13_gram114 box30129_13_gram115
private theorem box30129_13_gram113_checked : box30129_13_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram113_run box30129_13_gram113_left_eq box30129_13_gram113_right_eq box30129_13_gram114_checked box30129_13_gram115_checked

def box30129_13_gram105 : Tree 12 := .split 1 0x8652 5 8 (-57123958304348) box30129_13_gram106 box30129_13_gram113
private theorem box30129_13_gram105_checked : box30129_13_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram104_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram105_run box30129_13_gram105_left_eq box30129_13_gram105_right_eq box30129_13_gram106_checked box30129_13_gram113_checked

private def box30129_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram104_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582))).map Grid.toRows)
private def box30129_13_gram116_run0 : Option (Grid 12) := box30129_13_gram116_run0Rows.map Grid.ofRows
private theorem box30129_13_gram116_run0_eq : (box30129_13_gram104_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582)) = box30129_13_gram116_run0 := by decide +kernel

private theorem box30129_13_gram116_run : box30129_13_gram104_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582) = box30129_13_gram116_run0 :=
  box30129_13_gram116_run0_eq

private def box30129_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram116_run0 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram116_left : Option (Grid 12) := box30129_13_gram116_leftRows.map Grid.ofRows
private theorem box30129_13_gram116_left_eq : splitChild? row30129Orientation.signs box30129_13_gram116_run0 0 0 5 8 (-57123958304348) false = box30129_13_gram116_left := by decide +kernel

private def box30129_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram116_run0 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram116_right : Option (Grid 12) := box30129_13_gram116_rightRows.map Grid.ofRows
private theorem box30129_13_gram116_right_eq : splitChild? row30129Orientation.signs box30129_13_gram116_run0 0 0 5 8 (-57123958304348) true = box30129_13_gram116_right := by decide +kernel

private def box30129_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram116_left.bind (run row30129Orientation.signs 32 0xb6516120b165b1846184816460b2b0526052864250b16451612061ba42b8a6b564b560b5ba8550b26582b562b06281526152b052605250b1b185b2652194b284b18486b26582b0628152b05260325021321042b8b26581a486b26582a482b5623120321064b82194b28486b2a4b842b8b498b284984242513120321042b8b4982194984242b886b5ba85b485b285a2859852))).map Grid.toRows)
private def box30129_13_gram117_run0 : Option (Grid 12) := box30129_13_gram117_run0Rows.map Grid.ofRows
private theorem box30129_13_gram117_run0_eq : (box30129_13_gram116_left.bind (run row30129Orientation.signs 32 0xb6516120b165b1846184816460b2b0526052864250b16451612061ba42b8a6b564b560b5ba8550b26582b562b06281526152b052605250b1b185b2652194b284b18486b26582b0628152b05260325021321042b8b26581a486b26582a482b5623120321064b82194b28486b2a4b842b8b498b284984242513120321042b8b4982194984242b886b5ba85b485b285a2859852)) = box30129_13_gram117_run0 := by decide +kernel

private def box30129_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram117_run0.bind (run row30129Orientation.signs 32 0xb6516120b165b1846184816460b2b0526052864250b16451612061ba42b8a6b564b560b5ba8550b26582b562b06281526152b052605250b1b185b2652194b284b18486b26582b0628152b052603250213210))).map Grid.toRows)
private def box30129_13_gram117_run32 : Option (Grid 12) := box30129_13_gram117_run32Rows.map Grid.ofRows
private theorem box30129_13_gram117_run32_eq : (box30129_13_gram117_run0.bind (run row30129Orientation.signs 32 0xb6516120b165b1846184816460b2b0526052864250b16451612061ba42b8a6b564b560b5ba8550b26582b562b06281526152b052605250b1b185b2652194b284b18486b26582b0628152b052603250213210)) = box30129_13_gram117_run32 := by decide +kernel

private def box30129_13_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram117_run32.bind (run row30129Orientation.signs 9 0xb6516120b165b1846184816460b2b0526052))).map Grid.toRows)
private def box30129_13_gram117_run64 : Option (Grid 12) := box30129_13_gram117_run64Rows.map Grid.ofRows
private theorem box30129_13_gram117_run64_eq : (box30129_13_gram117_run32.bind (run row30129Orientation.signs 9 0xb6516120b165b1846184816460b2b0526052)) = box30129_13_gram117_run64 := by decide +kernel

private theorem box30129_13_gram117_run : box30129_13_gram116_left.bind (run row30129Orientation.signs 73 0xb6516120b165b1846184816460b2b0526052864250b16451612061ba42b8a6b564b560b5ba8550b26582b562b06281526152b052605250b1b185b2652194b284b18486b26582b0628152b05260325021321042b8b26581a486b26582a482b5623120321064b82194b28486b2a4b842b8b498b284984242513120321042b8b4982194984242b886b5ba85b485b285a2859852) = box30129_13_gram117_run64 :=
  run_from_eq row30129Orientation.signs 32 41 0xb6516120b165b1846184816460b2b0526052864250b16451612061ba42b8a6b564b560b5ba8550b26582b562b06281526152b052605250b1b185b2652194b284b18486b26582b0628152b05260325021321042b8b26581a486b26582a482b5623120321064b82194b28486b2a4b842b8b498b284984242513120321042b8b4982194984242b886b5ba85b485b285a2859852 box30129_13_gram117_run0_eq (run_from_eq row30129Orientation.signs 32 9 0xb6516120b165b1846184816460b2b0526052864250b16451612061ba42b8a6b564b560b5ba8550b26582b562b06281526152b052605250b1b185b2652194b284b18486b26582b0628152b052603250213210 box30129_13_gram117_run32_eq (box30129_13_gram117_run64_eq))

def box30129_13_gram117 : Tree 12 := .close 73 0xb6516120b165b1846184816460b2b0526052864250b16451612061ba42b8a6b564b560b5ba8550b26582b562b06281526152b052605250b1b185b2652194b284b18486b26582b0628152b05260325021321042b8b26581a486b26582a482b5623120321064b82194b28486b2a4b842b8b498b284984242513120321042b8b4982194984242b886b5ba85b485b285a2859852
private theorem box30129_13_gram117_checked : box30129_13_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram117_run (by decide +kernel)

private def box30129_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram116_right.bind (run row30129Orientation.signs 16 0xb98498424251984142b8b26581a42194658242b886b5b485a485b28565828152))).map Grid.toRows)
private def box30129_13_gram118_run0 : Option (Grid 12) := box30129_13_gram118_run0Rows.map Grid.ofRows
private theorem box30129_13_gram118_run0_eq : (box30129_13_gram116_right.bind (run row30129Orientation.signs 16 0xb98498424251984142b8b26581a42194658242b886b5b485a485b28565828152)) = box30129_13_gram118_run0 := by decide +kernel

private theorem box30129_13_gram118_run : box30129_13_gram116_right.bind (run row30129Orientation.signs 16 0xb98498424251984142b8b26581a42194658242b886b5b485a485b28565828152) = box30129_13_gram118_run0 :=
  box30129_13_gram118_run0_eq

def box30129_13_gram118 : Tree 12 := .close 16 0xb98498424251984142b8b26581a42194658242b886b5b485a485b28565828152
private theorem box30129_13_gram118_checked : box30129_13_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram118_run (by decide +kernel)

def box30129_13_gram116 : Tree 12 := .split 6 0x21944251219442b8b2656582 5 8 (-57123958304348) box30129_13_gram117 box30129_13_gram118
private theorem box30129_13_gram116_checked : box30129_13_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram104_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram116_run box30129_13_gram116_left_eq box30129_13_gram116_right_eq box30129_13_gram117_checked box30129_13_gram118_checked

def box30129_13_gram104 : Tree 12 := .split 3 0xb48575a49154 2 8 (-105525440703542) box30129_13_gram105 box30129_13_gram116
private theorem box30129_13_gram104_checked : box30129_13_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram102_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram104_run box30129_13_gram104_left_eq box30129_13_gram104_right_eq box30129_13_gram105_checked box30129_13_gram116_checked

def box30129_13_gram102 : Tree 12 := .split 0 0x0 4 5 (74447340409643) box30129_13_gram103 box30129_13_gram104
theorem box30129_13_gram102_checked : box30129_13_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram102_run box30129_13_gram102_left_eq box30129_13_gram102_right_eq box30129_13_gram103_checked box30129_13_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
