module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14457_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box14457_8_start : Option (Grid 12) := box14457_8_startRows.map Grid.ofRows
private theorem box14457_8_start_eq : (some (angleStart row14457Pattern row14457Cuts (206743370393976, 207112806300908))) = box14457_8_start := by decide +kernel

private def box14457_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_start.bind (run row14457Orientation.signs 12 0x80434310b0974081b0418490b697b19743814081a0717230))).map Grid.toRows)
private def box14457_8_gram0_run0 : Option (Grid 12) := box14457_8_gram0_run0Rows.map Grid.ofRows
private theorem box14457_8_gram0_run0_eq : (box14457_8_start.bind (run row14457Orientation.signs 12 0x80434310b0974081b0418490b697b19743814081a0717230)) = box14457_8_gram0_run0 := by decide +kernel

private theorem box14457_8_gram0_run : box14457_8_start.bind (run row14457Orientation.signs 12 0x80434310b0974081b0418490b697b19743814081a0717230) = box14457_8_gram0_run0 :=
  box14457_8_gram0_run0_eq

private def box14457_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram0_run0 0 0 4 7 (-112312277216502) false).map Grid.toRows)
private def box14457_8_gram0_left : Option (Grid 12) := box14457_8_gram0_leftRows.map Grid.ofRows
private theorem box14457_8_gram0_left_eq : splitChild? row14457Orientation.signs box14457_8_gram0_run0 0 0 4 7 (-112312277216502) false = box14457_8_gram0_left := by decide +kernel

private def box14457_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram0_run0 0 0 4 7 (-112312277216502) true).map Grid.toRows)
private def box14457_8_gram0_right : Option (Grid 12) := box14457_8_gram0_rightRows.map Grid.ofRows
private theorem box14457_8_gram0_right_eq : splitChild? row14457Orientation.signs box14457_8_gram0_run0 0 0 4 7 (-112312277216502) true = box14457_8_gram0_right := by decide +kernel

private def box14457_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram0_left.bind (run row14457Orientation.signs 7 0xa8b7649776a4ba746493b8407430))).map Grid.toRows)
private def box14457_8_gram1_run0 : Option (Grid 12) := box14457_8_gram1_run0Rows.map Grid.ofRows
private theorem box14457_8_gram1_run0_eq : (box14457_8_gram0_left.bind (run row14457Orientation.signs 7 0xa8b7649776a4ba746493b8407430)) = box14457_8_gram1_run0 := by decide +kernel

private theorem box14457_8_gram1_run : box14457_8_gram0_left.bind (run row14457Orientation.signs 7 0xa8b7649776a4ba746493b8407430) = box14457_8_gram1_run0 :=
  box14457_8_gram1_run0_eq

private def box14457_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram1_run0 0 0 3 4 (81571975470634) false).map Grid.toRows)
private def box14457_8_gram1_left : Option (Grid 12) := box14457_8_gram1_leftRows.map Grid.ofRows
private theorem box14457_8_gram1_left_eq : splitChild? row14457Orientation.signs box14457_8_gram1_run0 0 0 3 4 (81571975470634) false = box14457_8_gram1_left := by decide +kernel

private def box14457_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram1_run0 0 0 3 4 (81571975470634) true).map Grid.toRows)
private def box14457_8_gram1_right : Option (Grid 12) := box14457_8_gram1_rightRows.map Grid.ofRows
private theorem box14457_8_gram1_right_eq : splitChild? row14457Orientation.signs box14457_8_gram1_run0 0 0 3 4 (81571975470634) true = box14457_8_gram1_right := by decide +kernel

private def box14457_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram1_left.bind (run row14457Orientation.signs 32 0xa184a871a184a871a184a8714210a184a871849021306098b097a18481937483864391439043804343814081a871849032606098a184649381938643914390438043603243814081a87184903260609881938643914380436032))).map Grid.toRows)
private def box14457_8_gram2_run0 : Option (Grid 12) := box14457_8_gram2_run0Rows.map Grid.ofRows
private theorem box14457_8_gram2_run0_eq : (box14457_8_gram1_left.bind (run row14457Orientation.signs 32 0xa184a871a184a871a184a8714210a184a871849021306098b097a18481937483864391439043804343814081a871849032606098a184649381938643914390438043603243814081a87184903260609881938643914380436032)) = box14457_8_gram2_run0 := by decide +kernel

private def box14457_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram2_run0.bind (run row14457Orientation.signs 13 0xa184a871a184a871a184a8714210a184a871849021306098b097))).map Grid.toRows)
private def box14457_8_gram2_run32 : Option (Grid 12) := box14457_8_gram2_run32Rows.map Grid.ofRows
private theorem box14457_8_gram2_run32_eq : (box14457_8_gram2_run0.bind (run row14457Orientation.signs 13 0xa184a871a184a871a184a8714210a184a871849021306098b097)) = box14457_8_gram2_run32 := by decide +kernel

private theorem box14457_8_gram2_run : box14457_8_gram1_left.bind (run row14457Orientation.signs 45 0xa184a871a184a871a184a8714210a184a871849021306098b097a18481937483864391439043804343814081a871849032606098a184649381938643914390438043603243814081a87184903260609881938643914380436032) = box14457_8_gram2_run32 :=
  run_from_eq row14457Orientation.signs 32 13 0xa184a871a184a871a184a8714210a184a871849021306098b097a18481937483864391439043804343814081a871849032606098a184649381938643914390438043603243814081a87184903260609881938643914380436032 box14457_8_gram2_run0_eq (box14457_8_gram2_run32_eq)

private def box14457_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram2_run32 0 0 4 7 (-136846096291776) false).map Grid.toRows)
private def box14457_8_gram2_left : Option (Grid 12) := box14457_8_gram2_leftRows.map Grid.ofRows
private theorem box14457_8_gram2_left_eq : splitChild? row14457Orientation.signs box14457_8_gram2_run32 0 0 4 7 (-136846096291776) false = box14457_8_gram2_left := by decide +kernel

private def box14457_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram2_run32 0 0 4 7 (-136846096291776) true).map Grid.toRows)
private def box14457_8_gram2_right : Option (Grid 12) := box14457_8_gram2_rightRows.map Grid.ofRows
private theorem box14457_8_gram2_right_eq : splitChild? row14457Orientation.signs box14457_8_gram2_run32 0 0 4 7 (-136846096291776) true = box14457_8_gram2_right := by decide +kernel

private def box14457_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram2_left.bind (run row14457Orientation.signs 32 0xb291b290b940b1402130b9203210b0a7219792b672b6b285a0b470b4b1a4a0847263b062b63276a1a871829061803240213072b992b692a642a6a896b285b3a4a1846032a971a871b84082403240a230a3b742a6a896a3b4b6a4b3a461946094a184a0848643a871b041a230a9b7a3b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871))).map Grid.toRows)
private def box14457_8_gram3_run0 : Option (Grid 12) := box14457_8_gram3_run0Rows.map Grid.ofRows
private theorem box14457_8_gram3_run0_eq : (box14457_8_gram2_left.bind (run row14457Orientation.signs 32 0xb291b290b940b1402130b9203210b0a7219792b672b6b285a0b470b4b1a4a0847263b062b63276a1a871829061803240213072b992b692a642a6a896b285b3a4a1846032a971a871b84082403240a230a3b742a6a896a3b4b6a4b3a461946094a184a0848643a871b041a230a9b7a3b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871)) = box14457_8_gram3_run0 := by decide +kernel

private def box14457_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram3_run0.bind (run row14457Orientation.signs 32 0xb291b290b940b1402130b9203210b0a7219792b672b6b285a0b470b4b1a4a0847263b062b63276a1a871829061803240213072b992b692a642a6a896b285b3a4a1846032a971a871))).map Grid.toRows)
private def box14457_8_gram3_run32 : Option (Grid 12) := box14457_8_gram3_run32Rows.map Grid.ofRows
private theorem box14457_8_gram3_run32_eq : (box14457_8_gram3_run0.bind (run row14457Orientation.signs 32 0xb291b290b940b1402130b9203210b0a7219792b672b6b285a0b470b4b1a4a0847263b062b63276a1a871829061803240213072b992b692a642a6a896b285b3a4a1846032a971a871)) = box14457_8_gram3_run32 := by decide +kernel

private def box14457_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram3_run32.bind (run row14457Orientation.signs 4 0xb291b290b940b140))).map Grid.toRows)
private def box14457_8_gram3_run64 : Option (Grid 12) := box14457_8_gram3_run64Rows.map Grid.ofRows
private theorem box14457_8_gram3_run64_eq : (box14457_8_gram3_run32.bind (run row14457Orientation.signs 4 0xb291b290b940b140)) = box14457_8_gram3_run64 := by decide +kernel

private theorem box14457_8_gram3_run : box14457_8_gram2_left.bind (run row14457Orientation.signs 68 0xb291b290b940b1402130b9203210b0a7219792b672b6b285a0b470b4b1a4a0847263b062b63276a1a871829061803240213072b992b692a642a6a896b285b3a4a1846032a971a871b84082403240a230a3b742a6a896a3b4b6a4b3a461946094a184a0848643a871b041a230a9b7a3b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871) = box14457_8_gram3_run64 :=
  run_from_eq row14457Orientation.signs 32 36 0xb291b290b940b1402130b9203210b0a7219792b672b6b285a0b470b4b1a4a0847263b062b63276a1a871829061803240213072b992b692a642a6a896b285b3a4a1846032a971a871b84082403240a230a3b742a6a896a3b4b6a4b3a461946094a184a0848643a871b041a230a9b7a3b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871 box14457_8_gram3_run0_eq (run_from_eq row14457Orientation.signs 32 4 0xb291b290b940b1402130b9203210b0a7219792b672b6b285a0b470b4b1a4a0847263b062b63276a1a871829061803240213072b992b692a642a6a896b285b3a4a1846032a971a871 box14457_8_gram3_run32_eq (box14457_8_gram3_run64_eq))

def box14457_8_gram3 : Tree 12 := .close 68 0xb291b290b940b1402130b9203210b0a7219792b672b6b285a0b470b4b1a4a0847263b062b63276a1a871829061803240213072b992b692a642a6a896b285b3a4a1846032a971a871b84082403240a230a3b742a6a896a3b4b6a4b3a461946094a184a0848643a871b041a230a9b7a3b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871
private theorem box14457_8_gram3_checked : box14457_8_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box14457_8_gram3_run (by decide +kernel)

private def box14457_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram2_right.bind (run row14457Orientation.signs 32 0x42a6a260a0846032324042a64281a260213060323240a23042a6a896a3814281a971a260a2302130a184a0846032324042a6a896a3814281a971a2302130324042a6a184a0844281a230a89682b5a381a971b840a9b7a184a084ba74a874b074))).map Grid.toRows)
private def box14457_8_gram4_run0 : Option (Grid 12) := box14457_8_gram4_run0Rows.map Grid.ofRows
private theorem box14457_8_gram4_run0_eq : (box14457_8_gram2_right.bind (run row14457Orientation.signs 32 0x42a6a260a0846032324042a64281a260213060323240a23042a6a896a3814281a971a260a2302130a184a0846032324042a6a896a3814281a971a2302130324042a6a184a0844281a230a89682b5a381a971b840a9b7a184a084ba74a874b074)) = box14457_8_gram4_run0 := by decide +kernel

private def box14457_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram4_run0.bind (run row14457Orientation.signs 16 0x42a6a260a0846032324042a64281a260213060323240a23042a6a896a3814281))).map Grid.toRows)
private def box14457_8_gram4_run32 : Option (Grid 12) := box14457_8_gram4_run32Rows.map Grid.ofRows
private theorem box14457_8_gram4_run32_eq : (box14457_8_gram4_run0.bind (run row14457Orientation.signs 16 0x42a6a260a0846032324042a64281a260213060323240a23042a6a896a3814281)) = box14457_8_gram4_run32 := by decide +kernel

private theorem box14457_8_gram4_run : box14457_8_gram2_right.bind (run row14457Orientation.signs 48 0x42a6a260a0846032324042a64281a260213060323240a23042a6a896a3814281a971a260a2302130a184a0846032324042a6a896a3814281a971a2302130324042a6a184a0844281a230a89682b5a381a971b840a9b7a184a084ba74a874b074) = box14457_8_gram4_run32 :=
  run_from_eq row14457Orientation.signs 32 16 0x42a6a260a0846032324042a64281a260213060323240a23042a6a896a3814281a971a260a2302130a184a0846032324042a6a896a3814281a971a2302130324042a6a184a0844281a230a89682b5a381a971b840a9b7a184a084ba74a874b074 box14457_8_gram4_run0_eq (box14457_8_gram4_run32_eq)

private def box14457_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram4_run32 0 0 4 7 (-124579186754139) false).map Grid.toRows)
private def box14457_8_gram4_left : Option (Grid 12) := box14457_8_gram4_leftRows.map Grid.ofRows
private theorem box14457_8_gram4_left_eq : splitChild? row14457Orientation.signs box14457_8_gram4_run32 0 0 4 7 (-124579186754139) false = box14457_8_gram4_left := by decide +kernel

private def box14457_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram4_run32 0 0 4 7 (-124579186754139) true).map Grid.toRows)
private def box14457_8_gram4_right : Option (Grid 12) := box14457_8_gram4_rightRows.map Grid.ofRows
private theorem box14457_8_gram4_right_eq : splitChild? row14457Orientation.signs box14457_8_gram4_run32 0 0 4 7 (-124579186754139) true = box14457_8_gram4_right := by decide +kernel

private def box14457_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram4_left.bind (run row14457Orientation.signs 18 0xb296b28592b0b940b8408240b62042a6b285b062b840a230b285a3b4b6a4ba74b0748240))).map Grid.toRows)
private def box14457_8_gram5_run0 : Option (Grid 12) := box14457_8_gram5_run0Rows.map Grid.ofRows
private theorem box14457_8_gram5_run0_eq : (box14457_8_gram4_left.bind (run row14457Orientation.signs 18 0xb296b28592b0b940b8408240b62042a6b285b062b840a230b285a3b4b6a4ba74b0748240)) = box14457_8_gram5_run0 := by decide +kernel

private theorem box14457_8_gram5_run : box14457_8_gram4_left.bind (run row14457Orientation.signs 18 0xb296b28592b0b940b8408240b62042a6b285b062b840a230b285a3b4b6a4ba74b0748240) = box14457_8_gram5_run0 :=
  box14457_8_gram5_run0_eq

def box14457_8_gram5 : Tree 12 := .close 18 0xb296b28592b0b940b8408240b62042a6b285b062b840a230b285a3b4b6a4ba74b0748240
private theorem box14457_8_gram5_checked : box14457_8_gram5.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box14457_8_gram5_run (by decide +kernel)

private def box14457_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram4_right.bind (run row14457Orientation.signs 32 0xb08550b2b092b85292b0b290b940b840824092b692a642a6a29682b5b285b0624281a97192b0b940b8408240a230b62042a682b5b285a0b4b8a4b6a4a384a184ba74a874b0746032428182403240a2302130))).map Grid.toRows)
private def box14457_8_gram6_run0 : Option (Grid 12) := box14457_8_gram6_run0Rows.map Grid.ofRows
private theorem box14457_8_gram6_run0_eq : (box14457_8_gram4_right.bind (run row14457Orientation.signs 32 0xb08550b2b092b85292b0b290b940b840824092b692a642a6a29682b5b285b0624281a97192b0b940b8408240a230b62042a682b5b285a0b4b8a4b6a4a384a184ba74a874b0746032428182403240a2302130)) = box14457_8_gram6_run0 := by decide +kernel

private def box14457_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram6_run0.bind (run row14457Orientation.signs 9 0xb08550b2b092b85292b0b290b940b8408240))).map Grid.toRows)
private def box14457_8_gram6_run32 : Option (Grid 12) := box14457_8_gram6_run32Rows.map Grid.ofRows
private theorem box14457_8_gram6_run32_eq : (box14457_8_gram6_run0.bind (run row14457Orientation.signs 9 0xb08550b2b092b85292b0b290b940b8408240)) = box14457_8_gram6_run32 := by decide +kernel

private theorem box14457_8_gram6_run : box14457_8_gram4_right.bind (run row14457Orientation.signs 41 0xb08550b2b092b85292b0b290b940b840824092b692a642a6a29682b5b285b0624281a97192b0b940b8408240a230b62042a682b5b285a0b4b8a4b6a4a384a184ba74a874b0746032428182403240a2302130) = box14457_8_gram6_run32 :=
  run_from_eq row14457Orientation.signs 32 9 0xb08550b2b092b85292b0b290b940b840824092b692a642a6a29682b5b285b0624281a97192b0b940b8408240a230b62042a682b5b285a0b4b8a4b6a4a384a184ba74a874b0746032428182403240a2302130 box14457_8_gram6_run0_eq (box14457_8_gram6_run32_eq)

def box14457_8_gram6 : Tree 12 := .close 41 0xb08550b2b092b85292b0b290b940b840824092b692a642a6a29682b5b285b0624281a97192b0b940b8408240a230b62042a682b5b285a0b4b8a4b6a4a384a184ba74a874b0746032428182403240a2302130
private theorem box14457_8_gram6_checked : box14457_8_gram6.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box14457_8_gram6_run (by decide +kernel)

def box14457_8_gram4 : Tree 12 := .split 48 0x42a6a260a0846032324042a64281a260213060323240a23042a6a896a3814281a971a260a2302130a184a0846032324042a6a896a3814281a971a2302130324042a6a184a0844281a230a89682b5a381a971b840a9b7a184a084ba74a874b074 4 7 (-124579186754139) box14457_8_gram5 box14457_8_gram6
private theorem box14457_8_gram4_checked : box14457_8_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box14457_8_gram4_run box14457_8_gram4_left_eq box14457_8_gram4_right_eq box14457_8_gram5_checked box14457_8_gram6_checked

def box14457_8_gram2 : Tree 12 := .split 45 0xa184a871a184a871a184a8714210a184a871849021306098b097a18481937483864391439043804343814081a871849032606098a184649381938643914390438043603243814081a87184903260609881938643914380436032 4 7 (-136846096291776) box14457_8_gram3 box14457_8_gram4
private theorem box14457_8_gram2_checked : box14457_8_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box14457_8_gram2_run box14457_8_gram2_left_eq box14457_8_gram2_right_eq box14457_8_gram3_checked box14457_8_gram4_checked

private def box14457_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram1_right.bind (run row14457Orientation.signs 30 0x609481939143804360324081431081939143804340814310819391438043408184904310819391438043408184904310819391438043403143104031))).map Grid.toRows)
private def box14457_8_gram7_run0 : Option (Grid 12) := box14457_8_gram7_run0Rows.map Grid.ofRows
private theorem box14457_8_gram7_run0_eq : (box14457_8_gram1_right.bind (run row14457Orientation.signs 30 0x609481939143804360324081431081939143804340814310819391438043408184904310819391438043408184904310819391438043403143104031)) = box14457_8_gram7_run0 := by decide +kernel

private theorem box14457_8_gram7_run : box14457_8_gram1_right.bind (run row14457Orientation.signs 30 0x609481939143804360324081431081939143804340814310819391438043408184904310819391438043408184904310819391438043403143104031) = box14457_8_gram7_run0 :=
  box14457_8_gram7_run0_eq

private def box14457_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram7_run0 0 0 4 7 (-129667905826523) false).map Grid.toRows)
private def box14457_8_gram7_left : Option (Grid 12) := box14457_8_gram7_leftRows.map Grid.ofRows
private theorem box14457_8_gram7_left_eq : splitChild? row14457Orientation.signs box14457_8_gram7_run0 0 0 4 7 (-129667905826523) false = box14457_8_gram7_left := by decide +kernel

private def box14457_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram7_run0 0 0 4 7 (-129667905826523) true).map Grid.toRows)
private def box14457_8_gram7_right : Option (Grid 12) := box14457_8_gram7_rightRows.map Grid.ofRows
private theorem box14457_8_gram7_right_eq : splitChild? row14457Orientation.signs box14457_8_gram7_run0 0 0 4 7 (-129667905826523) true = box14457_8_gram7_right := by decide +kernel

private def box14457_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram7_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_8_gram8_run0 : Option (Grid 12) := box14457_8_gram8_run0Rows.map Grid.ofRows
private theorem box14457_8_gram8_run0_eq : (box14457_8_gram7_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_8_gram8_run0 := by decide +kernel

private theorem box14457_8_gram8_run : box14457_8_gram7_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_8_gram8_run0 :=
  box14457_8_gram8_run0_eq

def box14457_8_gram8 : Tree 12 := .close 1 0x7043
private theorem box14457_8_gram8_checked : box14457_8_gram8.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box14457_8_gram8_run (by decide +kernel)

private def box14457_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram7_right.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a230213043108193914380434081423132402130431042a6a0b4b074819391438043408142313240a23021304310421042a6a0b4b07481939143804340813260a23021304310a0b4ba74a374b07481939143804360324081a87132604310))).map Grid.toRows)
private def box14457_8_gram9_run0 : Option (Grid 12) := box14457_8_gram9_run0Rows.map Grid.ofRows
private theorem box14457_8_gram9_run0_eq : (box14457_8_gram7_right.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a230213043108193914380434081423132402130431042a6a0b4b074819391438043408142313240a23021304310421042a6a0b4b07481939143804340813260a23021304310a0b4ba74a374b07481939143804360324081a87132604310)) = box14457_8_gram9_run0 := by decide +kernel

private def box14457_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram9_run0.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a230213043108193914380434081423132402130431042a6a0b4b0748193))).map Grid.toRows)
private def box14457_8_gram9_run32 : Option (Grid 12) := box14457_8_gram9_run32Rows.map Grid.ofRows
private theorem box14457_8_gram9_run32_eq : (box14457_8_gram9_run0.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a230213043108193914380434081423132402130431042a6a0b4b0748193)) = box14457_8_gram9_run32 := by decide +kernel

private def box14457_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram9_run32.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b07481939143))).map Grid.toRows)
private def box14457_8_gram9_run64 : Option (Grid 12) := box14457_8_gram9_run64Rows.map Grid.ofRows
private theorem box14457_8_gram9_run64_eq : (box14457_8_gram9_run32.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b07481939143)) = box14457_8_gram9_run64 := by decide +kernel

private def box14457_8_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram9_run64.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a23021304310))).map Grid.toRows)
private def box14457_8_gram9_run96 : Option (Grid 12) := box14457_8_gram9_run96Rows.map Grid.ofRows
private theorem box14457_8_gram9_run96_eq : (box14457_8_gram9_run64.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a23021304310)) = box14457_8_gram9_run96 := by decide +kernel

private def box14457_8_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram9_run96.bind (run row14457Orientation.signs 20 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b0748193914380434081))).map Grid.toRows)
private def box14457_8_gram9_run128 : Option (Grid 12) := box14457_8_gram9_run128Rows.map Grid.ofRows
private theorem box14457_8_gram9_run128_eq : (box14457_8_gram9_run96.bind (run row14457Orientation.signs 20 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b0748193914380434081)) = box14457_8_gram9_run128 := by decide +kernel

private theorem box14457_8_gram9_run : box14457_8_gram7_right.bind (run row14457Orientation.signs 148 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a230213043108193914380434081423132402130431042a6a0b4b074819391438043408142313240a23021304310421042a6a0b4b07481939143804340813260a23021304310a0b4ba74a374b07481939143804360324081a87132604310) = box14457_8_gram9_run128 :=
  run_from_eq row14457Orientation.signs 32 116 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a230213043108193914380434081423132402130431042a6a0b4b074819391438043408142313240a23021304310421042a6a0b4b07481939143804340813260a23021304310a0b4ba74a374b07481939143804360324081a87132604310 box14457_8_gram9_run0_eq (run_from_eq row14457Orientation.signs 32 84 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a230213043108193914380434081423132402130431042a6a0b4b0748193 box14457_8_gram9_run32_eq (run_from_eq row14457Orientation.signs 32 52 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b07481939143 box14457_8_gram9_run64_eq (run_from_eq row14457Orientation.signs 32 20 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a23021304310 box14457_8_gram9_run96_eq (box14457_8_gram9_run128_eq))))

private def box14457_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram9_run128 0 0 3 4 (94509147466493) false).map Grid.toRows)
private def box14457_8_gram9_left : Option (Grid 12) := box14457_8_gram9_leftRows.map Grid.ofRows
private theorem box14457_8_gram9_left_eq : splitChild? row14457Orientation.signs box14457_8_gram9_run128 0 0 3 4 (94509147466493) false = box14457_8_gram9_left := by decide +kernel

private def box14457_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram9_run128 0 0 3 4 (94509147466493) true).map Grid.toRows)
private def box14457_8_gram9_right : Option (Grid 12) := box14457_8_gram9_rightRows.map Grid.ofRows
private theorem box14457_8_gram9_right_eq : splitChild? row14457Orientation.signs box14457_8_gram9_run128 0 0 3 4 (94509147466493) true = box14457_8_gram9_right := by decide +kernel

private def box14457_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram9_left.bind (run row14457Orientation.signs 32 0x70b4b074706360b2b0924092b96276a1423192b042b0b290b9402130b6206120321060986197219792b6b285a184b0747263a8439043b062b632603286a176a140816180b940b840824032402130609892a642a6b285b8a4b6a4a184a874b374b074849364938193a843864391436143b043904380436032a97142314031849082403240a2302130))).map Grid.toRows)
private def box14457_8_gram10_run0 : Option (Grid 12) := box14457_8_gram10_run0Rows.map Grid.ofRows
private theorem box14457_8_gram10_run0_eq : (box14457_8_gram9_left.bind (run row14457Orientation.signs 32 0x70b4b074706360b2b0924092b96276a1423192b042b0b290b9402130b6206120321060986197219792b6b285a184b0747263a8439043b062b632603286a176a140816180b940b840824032402130609892a642a6b285b8a4b6a4a184a874b374b074849364938193a843864391436143b043904380436032a97142314031849082403240a2302130)) = box14457_8_gram10_run0 := by decide +kernel

private def box14457_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram10_run0.bind (run row14457Orientation.signs 32 0x70b4b074706360b2b0924092b96276a1423192b042b0b290b9402130b6206120321060986197219792b6b285a184b0747263a8439043b062b632603286a176a140816180b940b840))).map Grid.toRows)
private def box14457_8_gram10_run32 : Option (Grid 12) := box14457_8_gram10_run32Rows.map Grid.ofRows
private theorem box14457_8_gram10_run32_eq : (box14457_8_gram10_run0.bind (run row14457Orientation.signs 32 0x70b4b074706360b2b0924092b96276a1423192b042b0b290b9402130b6206120321060986197219792b6b285a184b0747263a8439043b062b632603286a176a140816180b940b840)) = box14457_8_gram10_run32 := by decide +kernel

private def box14457_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram10_run32.bind (run row14457Orientation.signs 4 0x70b4b074706360b2))).map Grid.toRows)
private def box14457_8_gram10_run64 : Option (Grid 12) := box14457_8_gram10_run64Rows.map Grid.ofRows
private theorem box14457_8_gram10_run64_eq : (box14457_8_gram10_run32.bind (run row14457Orientation.signs 4 0x70b4b074706360b2)) = box14457_8_gram10_run64 := by decide +kernel

private theorem box14457_8_gram10_run : box14457_8_gram9_left.bind (run row14457Orientation.signs 68 0x70b4b074706360b2b0924092b96276a1423192b042b0b290b9402130b6206120321060986197219792b6b285a184b0747263a8439043b062b632603286a176a140816180b940b840824032402130609892a642a6b285b8a4b6a4a184a874b374b074849364938193a843864391436143b043904380436032a97142314031849082403240a2302130) = box14457_8_gram10_run64 :=
  run_from_eq row14457Orientation.signs 32 36 0x70b4b074706360b2b0924092b96276a1423192b042b0b290b9402130b6206120321060986197219792b6b285a184b0747263a8439043b062b632603286a176a140816180b940b840824032402130609892a642a6b285b8a4b6a4a184a874b374b074849364938193a843864391436143b043904380436032a97142314031849082403240a2302130 box14457_8_gram10_run0_eq (run_from_eq row14457Orientation.signs 32 4 0x70b4b074706360b2b0924092b96276a1423192b042b0b290b9402130b6206120321060986197219792b6b285a184b0747263a8439043b062b632603286a176a140816180b940b840 box14457_8_gram10_run32_eq (box14457_8_gram10_run64_eq))

def box14457_8_gram10 : Tree 12 := .close 68 0x70b4b074706360b2b0924092b96276a1423192b042b0b290b9402130b6206120321060986197219792b6b285a184b0747263a8439043b062b632603286a176a140816180b940b840824032402130609892a642a6b285b8a4b6a4a184a874b374b074849364938193a843864391436143b043904380436032a97142314031849082403240a2302130
private theorem box14457_8_gram10_checked : box14457_8_gram10.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box14457_8_gram10_run (by decide +kernel)

private def box14457_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram9_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_8_gram11_run0 : Option (Grid 12) := box14457_8_gram11_run0Rows.map Grid.ofRows
private theorem box14457_8_gram11_run0_eq : (box14457_8_gram9_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_8_gram11_run0 := by decide +kernel

private theorem box14457_8_gram11_run : box14457_8_gram9_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_8_gram11_run0 :=
  box14457_8_gram11_run0_eq

def box14457_8_gram11 : Tree 12 := .close 1 0x7043
private theorem box14457_8_gram11_checked : box14457_8_gram11.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box14457_8_gram11_run (by decide +kernel)

def box14457_8_gram9 : Tree 12 := .split 148 0x42a6a0b4a374b07480434081423184903240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b46194a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a230213043108193914380434081423132402130431042a6a0b4b074819391438043408142313240a23021304310421042a6a0b4b07481939143804340813260a23021304310a0b4ba74a374b07481939143804360324081a87132604310 3 4 (94509147466493) box14457_8_gram10 box14457_8_gram11
private theorem box14457_8_gram9_checked : box14457_8_gram9.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box14457_8_gram9_run box14457_8_gram9_left_eq box14457_8_gram9_right_eq box14457_8_gram10_checked box14457_8_gram11_checked

def box14457_8_gram7 : Tree 12 := .split 30 0x609481939143804360324081431081939143804340814310819391438043408184904310819391438043408184904310819391438043403143104031 4 7 (-129667905826523) box14457_8_gram8 box14457_8_gram9
private theorem box14457_8_gram7_checked : box14457_8_gram7.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box14457_8_gram7_run box14457_8_gram7_left_eq box14457_8_gram7_right_eq box14457_8_gram8_checked box14457_8_gram9_checked

def box14457_8_gram1 : Tree 12 := .split 7 0xa8b7649776a4ba746493b8407430 3 4 (81571975470634) box14457_8_gram2 box14457_8_gram7
private theorem box14457_8_gram1_checked : box14457_8_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box14457_8_gram1_run box14457_8_gram1_left_eq box14457_8_gram1_right_eq box14457_8_gram2_checked box14457_8_gram7_checked

private def box14457_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram0_right.bind (run row14457Orientation.signs 4 0xa871a8b7ba74b840))).map Grid.toRows)
private def box14457_8_gram12_run0 : Option (Grid 12) := box14457_8_gram12_run0Rows.map Grid.ofRows
private theorem box14457_8_gram12_run0_eq : (box14457_8_gram0_right.bind (run row14457Orientation.signs 4 0xa871a8b7ba74b840)) = box14457_8_gram12_run0 := by decide +kernel

private theorem box14457_8_gram12_run : box14457_8_gram0_right.bind (run row14457Orientation.signs 4 0xa871a8b7ba74b840) = box14457_8_gram12_run0 :=
  box14457_8_gram12_run0_eq

private def box14457_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram12_run0 0 0 3 4 (81571975470634) false).map Grid.toRows)
private def box14457_8_gram12_left : Option (Grid 12) := box14457_8_gram12_leftRows.map Grid.ofRows
private theorem box14457_8_gram12_left_eq : splitChild? row14457Orientation.signs box14457_8_gram12_run0 0 0 3 4 (81571975470634) false = box14457_8_gram12_left := by decide +kernel

private def box14457_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram12_run0 0 0 3 4 (81571975470634) true).map Grid.toRows)
private def box14457_8_gram12_right : Option (Grid 12) := box14457_8_gram12_rightRows.map Grid.ofRows
private theorem box14457_8_gram12_right_eq : splitChild? row14457Orientation.signs box14457_8_gram12_run0 0 0 3 4 (81571975470634) true = box14457_8_gram12_right := by decide +kernel

private def box14457_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram12_left.bind (run row14457Orientation.signs 32 0xb92092b692a6b285b6a4b84082404210649742a676a1408184906180a2302130a1b4b9a4a3946194a084a974a874b174b07464938193914390438043603243814081849032606098a9b7b1a7ba74819374838643914390438043))).map Grid.toRows)
private def box14457_8_gram13_run0 : Option (Grid 12) := box14457_8_gram13_run0Rows.map Grid.ofRows
private theorem box14457_8_gram13_run0_eq : (box14457_8_gram12_left.bind (run row14457Orientation.signs 32 0xb92092b692a6b285b6a4b84082404210649742a676a1408184906180a2302130a1b4b9a4a3946194a084a974a874b174b07464938193914390438043603243814081849032606098a9b7b1a7ba74819374838643914390438043)) = box14457_8_gram13_run0 := by decide +kernel

private def box14457_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram13_run0.bind (run row14457Orientation.signs 13 0xb92092b692a6b285b6a4b84082404210649742a676a140818490))).map Grid.toRows)
private def box14457_8_gram13_run32 : Option (Grid 12) := box14457_8_gram13_run32Rows.map Grid.ofRows
private theorem box14457_8_gram13_run32_eq : (box14457_8_gram13_run0.bind (run row14457Orientation.signs 13 0xb92092b692a6b285b6a4b84082404210649742a676a140818490)) = box14457_8_gram13_run32 := by decide +kernel

private theorem box14457_8_gram13_run : box14457_8_gram12_left.bind (run row14457Orientation.signs 45 0xb92092b692a6b285b6a4b84082404210649742a676a1408184906180a2302130a1b4b9a4a3946194a084a974a874b174b07464938193914390438043603243814081849032606098a9b7b1a7ba74819374838643914390438043) = box14457_8_gram13_run32 :=
  run_from_eq row14457Orientation.signs 32 13 0xb92092b692a6b285b6a4b84082404210649742a676a1408184906180a2302130a1b4b9a4a3946194a084a974a874b174b07464938193914390438043603243814081849032606098a9b7b1a7ba74819374838643914390438043 box14457_8_gram13_run0_eq (box14457_8_gram13_run32_eq)

def box14457_8_gram13 : Tree 12 := .close 45 0xb92092b692a6b285b6a4b84082404210649742a676a1408184906180a2302130a1b4b9a4a3946194a084a974a874b174b07464938193914390438043603243814081849032606098a9b7b1a7ba74819374838643914390438043
private theorem box14457_8_gram13_checked : box14457_8_gram13.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box14457_8_gram13_run (by decide +kernel)

private def box14457_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram12_right.bind (run row14457Orientation.signs 15 0x408184908193914380434310408181939143804384904310804340818490))).map Grid.toRows)
private def box14457_8_gram14_run0 : Option (Grid 12) := box14457_8_gram14_run0Rows.map Grid.ofRows
private theorem box14457_8_gram14_run0_eq : (box14457_8_gram12_right.bind (run row14457Orientation.signs 15 0x408184908193914380434310408181939143804384904310804340818490)) = box14457_8_gram14_run0 := by decide +kernel

private theorem box14457_8_gram14_run : box14457_8_gram12_right.bind (run row14457Orientation.signs 15 0x408184908193914380434310408181939143804384904310804340818490) = box14457_8_gram14_run0 :=
  box14457_8_gram14_run0_eq

private def box14457_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram14_run0 0 0 4 7 (-86497497208452) false).map Grid.toRows)
private def box14457_8_gram14_left : Option (Grid 12) := box14457_8_gram14_leftRows.map Grid.ofRows
private theorem box14457_8_gram14_left_eq : splitChild? row14457Orientation.signs box14457_8_gram14_run0 0 0 4 7 (-86497497208452) false = box14457_8_gram14_left := by decide +kernel

private def box14457_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram14_run0 0 0 4 7 (-86497497208452) true).map Grid.toRows)
private def box14457_8_gram14_right : Option (Grid 12) := box14457_8_gram14_rightRows.map Grid.ofRows
private theorem box14457_8_gram14_right_eq : splitChild? row14457Orientation.signs box14457_8_gram14_run0 0 0 4 7 (-86497497208452) true = box14457_8_gram14_right := by decide +kernel

private def box14457_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram14_left.bind (run row14457Orientation.signs 8 0x3260b17460436032b1a7a184ba74a874))).map Grid.toRows)
private def box14457_8_gram15_run0 : Option (Grid 12) := box14457_8_gram15_run0Rows.map Grid.ofRows
private theorem box14457_8_gram15_run0_eq : (box14457_8_gram14_left.bind (run row14457Orientation.signs 8 0x3260b17460436032b1a7a184ba74a874)) = box14457_8_gram15_run0 := by decide +kernel

private theorem box14457_8_gram15_run : box14457_8_gram14_left.bind (run row14457Orientation.signs 8 0x3260b17460436032b1a7a184ba74a874) = box14457_8_gram15_run0 :=
  box14457_8_gram15_run0_eq

private def box14457_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram15_run0 0 0 3 4 (94509147466493) false).map Grid.toRows)
private def box14457_8_gram15_left : Option (Grid 12) := box14457_8_gram15_leftRows.map Grid.ofRows
private theorem box14457_8_gram15_left_eq : splitChild? row14457Orientation.signs box14457_8_gram15_run0 0 0 3 4 (94509147466493) false = box14457_8_gram15_left := by decide +kernel

private def box14457_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_8_gram15_run0 0 0 3 4 (94509147466493) true).map Grid.toRows)
private def box14457_8_gram15_right : Option (Grid 12) := box14457_8_gram15_rightRows.map Grid.ofRows
private theorem box14457_8_gram15_right_eq : splitChild? row14457Orientation.signs box14457_8_gram15_run0 0 0 3 4 (94509147466493) true = box14457_8_gram15_right := by decide +kernel

private def box14457_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram15_left.bind (run row14457Orientation.signs 32 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b285726376a1423192b06180b84082403240213072b9619792a642a6b285a184a874a843603276a1423184906180b940b84082403240a23021306098a9b742a6a184a084b074a84386436143b04390436032408142313260b940a23042106098b6a46194a384a084a874b07484936493819386439143b043904380436032b34140312130))).map Grid.toRows)
private def box14457_8_gram16_run0 : Option (Grid 12) := box14457_8_gram16_run0Rows.map Grid.ofRows
private theorem box14457_8_gram16_run0_eq : (box14457_8_gram15_left.bind (run row14457Orientation.signs 32 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b285726376a1423192b06180b84082403240213072b9619792a642a6b285a184a874a843603276a1423184906180b940b84082403240a23021306098a9b742a6a184a084b074a84386436143b04390436032408142313260b940a23042106098b6a46194a384a084a874b07484936493819386439143b043904380436032b34140312130)) = box14457_8_gram16_run0 := by decide +kernel

private def box14457_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram16_run0.bind (run row14457Orientation.signs 32 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b285726376a1423192b06180b84082403240213072b9619792a642a6b285a184a874a843603276a1423184906180b940b84082403240a23021306098a9b742a6a184a084))).map Grid.toRows)
private def box14457_8_gram16_run32 : Option (Grid 12) := box14457_8_gram16_run32Rows.map Grid.ofRows
private theorem box14457_8_gram16_run32_eq : (box14457_8_gram16_run0.bind (run row14457Orientation.signs 32 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b285726376a1423192b06180b84082403240213072b9619792a642a6b285a184a874a843603276a1423184906180b940b84082403240a23021306098a9b742a6a184a084)) = box14457_8_gram16_run32 := by decide +kernel

private def box14457_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram16_run32.bind (run row14457Orientation.signs 18 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b2857263))).map Grid.toRows)
private def box14457_8_gram16_run64 : Option (Grid 12) := box14457_8_gram16_run64Rows.map Grid.ofRows
private theorem box14457_8_gram16_run64_eq : (box14457_8_gram16_run32.bind (run row14457Orientation.signs 18 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b2857263)) = box14457_8_gram16_run64 := by decide +kernel

private theorem box14457_8_gram16_run : box14457_8_gram15_left.bind (run row14457Orientation.signs 82 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b285726376a1423192b06180b84082403240213072b9619792a642a6b285a184a874a843603276a1423184906180b940b84082403240a23021306098a9b742a6a184a084b074a84386436143b04390436032408142313260b940a23042106098b6a46194a384a084a874b07484936493819386439143b043904380436032b34140312130) = box14457_8_gram16_run64 :=
  run_from_eq row14457Orientation.signs 32 50 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b285726376a1423192b06180b84082403240213072b9619792a642a6b285a184a874a843603276a1423184906180b940b84082403240a23021306098a9b742a6a184a084b074a84386436143b04390436032408142313260b940a23042106098b6a46194a384a084a874b07484936493819386439143b043904380436032b34140312130 box14457_8_gram16_run0_eq (run_from_eq row14457Orientation.signs 32 18 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b285726376a1423192b06180b84082403240213072b9619792a642a6b285a184a874a843603276a1423184906180b940b84082403240a23021306098a9b742a6a184a084 box14457_8_gram16_run32_eq (box14457_8_gram16_run64_eq))

def box14457_8_gram16 : Tree 12 := .close 82 0xb940b92092b6b285b6a4b062b63264324231824032402130b6974296927682b5b285726376a1423192b06180b84082403240213072b9619792a642a6b285a184a874a843603276a1423184906180b940b84082403240a23021306098a9b742a6a184a084b074a84386436143b04390436032408142313260b940a23042106098b6a46194a384a084a874b07484936493819386439143b043904380436032b34140312130
private theorem box14457_8_gram16_checked : box14457_8_gram16.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box14457_8_gram16_run (by decide +kernel)

private def box14457_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram15_right.bind (run row14457Orientation.signs 27 0x209882b590434031b2908290b940b84092a6a974b0748493b04390438043a971a2304310a384a184a084a8748493a843914340314310))).map Grid.toRows)
private def box14457_8_gram17_run0 : Option (Grid 12) := box14457_8_gram17_run0Rows.map Grid.ofRows
private theorem box14457_8_gram17_run0_eq : (box14457_8_gram15_right.bind (run row14457Orientation.signs 27 0x209882b590434031b2908290b940b84092a6a974b0748493b04390438043a971a2304310a384a184a084a8748493a843914340314310)) = box14457_8_gram17_run0 := by decide +kernel

private theorem box14457_8_gram17_run : box14457_8_gram15_right.bind (run row14457Orientation.signs 27 0x209882b590434031b2908290b940b84092a6a974b0748493b04390438043a971a2304310a384a184a084a8748493a843914340314310) = box14457_8_gram17_run0 :=
  box14457_8_gram17_run0_eq

def box14457_8_gram17 : Tree 12 := .close 27 0x209882b590434031b2908290b940b84092a6a974b0748493b04390438043a971a2304310a384a184a084a8748493a843914340314310
private theorem box14457_8_gram17_checked : box14457_8_gram17.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box14457_8_gram17_run (by decide +kernel)

def box14457_8_gram15 : Tree 12 := .split 8 0x3260b17460436032b1a7a184ba74a874 3 4 (94509147466493) box14457_8_gram16 box14457_8_gram17
private theorem box14457_8_gram15_checked : box14457_8_gram15.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box14457_8_gram15_run box14457_8_gram15_left_eq box14457_8_gram15_right_eq box14457_8_gram16_checked box14457_8_gram17_checked

private def box14457_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_8_gram14_right.bind (run row14457Orientation.signs 5 0x84738743874184904310))).map Grid.toRows)
private def box14457_8_gram18_run0 : Option (Grid 12) := box14457_8_gram18_run0Rows.map Grid.ofRows
private theorem box14457_8_gram18_run0_eq : (box14457_8_gram14_right.bind (run row14457Orientation.signs 5 0x84738743874184904310)) = box14457_8_gram18_run0 := by decide +kernel

private theorem box14457_8_gram18_run : box14457_8_gram14_right.bind (run row14457Orientation.signs 5 0x84738743874184904310) = box14457_8_gram18_run0 :=
  box14457_8_gram18_run0_eq

def box14457_8_gram18 : Tree 12 := .close 5 0x84738743874184904310
private theorem box14457_8_gram18_checked : box14457_8_gram18.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box14457_8_gram18_run (by decide +kernel)

def box14457_8_gram14 : Tree 12 := .split 15 0x408184908193914380434310408181939143804384904310804340818490 4 7 (-86497497208452) box14457_8_gram15 box14457_8_gram18
private theorem box14457_8_gram14_checked : box14457_8_gram14.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box14457_8_gram14_run box14457_8_gram14_left_eq box14457_8_gram14_right_eq box14457_8_gram15_checked box14457_8_gram18_checked

def box14457_8_gram12 : Tree 12 := .split 4 0xa871a8b7ba74b840 3 4 (81571975470634) box14457_8_gram13 box14457_8_gram14
private theorem box14457_8_gram12_checked : box14457_8_gram12.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_8_gram12_run box14457_8_gram12_left_eq box14457_8_gram12_right_eq box14457_8_gram13_checked box14457_8_gram14_checked

def box14457_8_gram0 : Tree 12 := .split 12 0x80434310b0974081b0418490b697b19743814081a0717230 4 7 (-112312277216502) box14457_8_gram1 box14457_8_gram12
private theorem box14457_8_gram0_checked : box14457_8_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_8_start = true :=
  Tree.checkToFrom_split_eq box14457_8_gram0_run box14457_8_gram0_left_eq box14457_8_gram0_right_eq box14457_8_gram1_checked box14457_8_gram12_checked

def box14457_8 : CoherenceTree 12 := .box box14457_8_gram0

theorem box14457_8_checked : box14457_8.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box14457_8_gram0)
    box14457_8_start_eq box14457_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
