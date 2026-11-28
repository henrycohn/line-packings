module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12313_14_start : Option (Grid 12) := box12313_14_startRows.map Grid.ofRows
private theorem box12313_14_start_eq : (some (angleStart row12313Pattern row12313Cuts (208959985835573, 209329421742506))) = box12313_14_start := by decide +kernel

private def box12313_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_start.bind (run row12313Orientation.signs 3 0x3210a3862130))).map Grid.toRows)
private def box12313_14_gram0_run0 : Option (Grid 12) := box12313_14_gram0_run0Rows.map Grid.ofRows
private theorem box12313_14_gram0_run0_eq : (box12313_14_start.bind (run row12313Orientation.signs 3 0x3210a3862130)) = box12313_14_gram0_run0 := by decide +kernel

private theorem box12313_14_gram0_run : box12313_14_start.bind (run row12313Orientation.signs 3 0x3210a3862130) = box12313_14_gram0_run0 :=
  box12313_14_gram0_run0_eq

private def box12313_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram0_run0 0 0 6 11 (-115280204358798) false).map Grid.toRows)
private def box12313_14_gram0_left : Option (Grid 12) := box12313_14_gram0_leftRows.map Grid.ofRows
private theorem box12313_14_gram0_left_eq : splitChild? row12313Orientation.signs box12313_14_gram0_run0 0 0 6 11 (-115280204358798) false = box12313_14_gram0_left := by decide +kernel

private def box12313_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram0_run0 0 0 6 11 (-115280204358798) true).map Grid.toRows)
private def box12313_14_gram0_right : Option (Grid 12) := box12313_14_gram0_rightRows.map Grid.ofRows
private theorem box12313_14_gram0_right_eq : splitChild? row12313Orientation.signs box12313_14_gram0_run0 0 0 6 11 (-115280204358798) true = box12313_14_gram0_right := by decide +kernel

private def box12313_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram0_left.bind (run row12313Orientation.signs 21 0x213061203210a3b763b7a7b686b2b6826082b9626032213032b8b286829564ba63b785b692b682b6b386))).map Grid.toRows)
private def box12313_14_gram1_run0 : Option (Grid 12) := box12313_14_gram1_run0Rows.map Grid.ofRows
private theorem box12313_14_gram1_run0_eq : (box12313_14_gram0_left.bind (run row12313Orientation.signs 21 0x213061203210a3b763b7a7b686b2b6826082b9626032213032b8b286829564ba63b785b692b682b6b386)) = box12313_14_gram1_run0 := by decide +kernel

private theorem box12313_14_gram1_run : box12313_14_gram0_left.bind (run row12313Orientation.signs 21 0x213061203210a3b763b7a7b686b2b6826082b9626032213032b8b286829564ba63b785b692b682b6b386) = box12313_14_gram1_run0 :=
  box12313_14_gram1_run0_eq

private def box12313_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram1_run0 0 0 9 11 (-78532418274462) false).map Grid.toRows)
private def box12313_14_gram1_left : Option (Grid 12) := box12313_14_gram1_leftRows.map Grid.ofRows
private theorem box12313_14_gram1_left_eq : splitChild? row12313Orientation.signs box12313_14_gram1_run0 0 0 9 11 (-78532418274462) false = box12313_14_gram1_left := by decide +kernel

private def box12313_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram1_run0 0 0 9 11 (-78532418274462) true).map Grid.toRows)
private def box12313_14_gram1_right : Option (Grid 12) := box12313_14_gram1_rightRows.map Grid.ofRows
private theorem box12313_14_gram1_right_eq : splitChild? row12313Orientation.signs box12313_14_gram1_run0 0 0 9 11 (-78532418274462) true = box12313_14_gram1_right := by decide +kernel

private def box12313_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram1_left.bind (run row12313Orientation.signs 17 0x43212130431032b843b7b4a674a6429682958592402174b964b942b992b6b496b296))).map Grid.toRows)
private def box12313_14_gram2_run0 : Option (Grid 12) := box12313_14_gram2_run0Rows.map Grid.ofRows
private theorem box12313_14_gram2_run0_eq : (box12313_14_gram1_left.bind (run row12313Orientation.signs 17 0x43212130431032b843b7b4a674a6429682958592402174b964b942b992b6b496b296)) = box12313_14_gram2_run0 := by decide +kernel

private theorem box12313_14_gram2_run : box12313_14_gram1_left.bind (run row12313Orientation.signs 17 0x43212130431032b843b7b4a674a6429682958592402174b964b942b992b6b496b296) = box12313_14_gram2_run0 :=
  box12313_14_gram2_run0_eq

def box12313_14_gram2 : Tree 12 := .close 17 0x43212130431032b843b7b4a674a6429682958592402174b964b942b992b6b496b296
private theorem box12313_14_gram2_checked : box12313_14_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_14_gram2_run (by decide +kernel)

private def box12313_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram1_right.bind (run row12313Orientation.signs 29 0x61a4a1949174a9b291b2b1a2b182b162a142b132a1326132213074b964b942b932b8b497a9b674a64296b286a2868295b985928585b964b93210))).map Grid.toRows)
private def box12313_14_gram3_run0 : Option (Grid 12) := box12313_14_gram3_run0Rows.map Grid.ofRows
private theorem box12313_14_gram3_run0_eq : (box12313_14_gram1_right.bind (run row12313Orientation.signs 29 0x61a4a1949174a9b291b2b1a2b182b162a142b132a1326132213074b964b942b932b8b497a9b674a64296b286a2868295b985928585b964b93210)) = box12313_14_gram3_run0 := by decide +kernel

private theorem box12313_14_gram3_run : box12313_14_gram1_right.bind (run row12313Orientation.signs 29 0x61a4a1949174a9b291b2b1a2b182b162a142b132a1326132213074b964b942b932b8b497a9b674a64296b286a2868295b985928585b964b93210) = box12313_14_gram3_run0 :=
  box12313_14_gram3_run0_eq

def box12313_14_gram3 : Tree 12 := .close 29 0x61a4a1949174a9b291b2b1a2b182b162a142b132a1326132213074b964b942b932b8b497a9b674a64296b286a2868295b985928585b964b93210
private theorem box12313_14_gram3_checked : box12313_14_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_14_gram3_run (by decide +kernel)

def box12313_14_gram1 : Tree 12 := .split 21 0x213061203210a3b763b7a7b686b2b6826082b9626032213032b8b286829564ba63b785b692b682b6b386 9 11 (-78532418274462) box12313_14_gram2 box12313_14_gram3
private theorem box12313_14_gram1_checked : box12313_14_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_14_gram1_run box12313_14_gram1_left_eq box12313_14_gram1_right_eq box12313_14_gram2_checked box12313_14_gram3_checked

private theorem box12313_14_gram4_run : box12313_14_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_14_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_14_gram0_right

private def box12313_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram0_right 0 0 9 11 (-113890835932555) false).map Grid.toRows)
private def box12313_14_gram4_left : Option (Grid 12) := box12313_14_gram4_leftRows.map Grid.ofRows
private theorem box12313_14_gram4_left_eq : splitChild? row12313Orientation.signs box12313_14_gram0_right 0 0 9 11 (-113890835932555) false = box12313_14_gram4_left := by decide +kernel

private def box12313_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram0_right 0 0 9 11 (-113890835932555) true).map Grid.toRows)
private def box12313_14_gram4_right : Option (Grid 12) := box12313_14_gram4_rightRows.map Grid.ofRows
private theorem box12313_14_gram4_right_eq : splitChild? row12313Orientation.signs box12313_14_gram0_right 0 0 9 11 (-113890835932555) true = box12313_14_gram4_right := by decide +kernel

private def box12313_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram4_left.bind (run row12313Orientation.signs 32 0x32a953b8a9b743b7b49774a6b29597b492a3403121304310321085b964b9403121304310321032a993b8a9b7a3b743b7b497b39797b4b97492a3403121303210b49774a62130321064b932a993b8a9b7a3b743b7b39797b4b97492a321303210b49774a62130321064b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b39792b692b5))).map Grid.toRows)
private def box12313_14_gram5_run0 : Option (Grid 12) := box12313_14_gram5_run0Rows.map Grid.ofRows
private theorem box12313_14_gram5_run0_eq : (box12313_14_gram4_left.bind (run row12313Orientation.signs 32 0x32a953b8a9b743b7b49774a6b29597b492a3403121304310321085b964b9403121304310321032a993b8a9b7a3b743b7b497b39797b4b97492a3403121303210b49774a62130321064b932a993b8a9b7a3b743b7b39797b4b97492a321303210b49774a62130321064b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b39792b692b5)) = box12313_14_gram5_run0 := by decide +kernel

private def box12313_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram5_run0.bind (run row12313Orientation.signs 32 0x32a953b8a9b743b7b49774a6b29597b492a3403121304310321085b964b9403121304310321032a993b8a9b7a3b743b7b497b39797b4b97492a3403121303210b49774a62130321064b9))).map Grid.toRows)
private def box12313_14_gram5_run32 : Option (Grid 12) := box12313_14_gram5_run32Rows.map Grid.ofRows
private theorem box12313_14_gram5_run32_eq : (box12313_14_gram5_run0.bind (run row12313Orientation.signs 32 0x32a953b8a9b743b7b49774a6b29597b492a3403121304310321085b964b9403121304310321032a993b8a9b7a3b743b7b497b39797b4b97492a3403121303210b49774a62130321064b9)) = box12313_14_gram5_run32 := by decide +kernel

private def box12313_14_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram5_run32.bind (run row12313Orientation.signs 5 0x32a953b8a9b743b7b497))).map Grid.toRows)
private def box12313_14_gram5_run64 : Option (Grid 12) := box12313_14_gram5_run64Rows.map Grid.ofRows
private theorem box12313_14_gram5_run64_eq : (box12313_14_gram5_run32.bind (run row12313Orientation.signs 5 0x32a953b8a9b743b7b497)) = box12313_14_gram5_run64 := by decide +kernel

private theorem box12313_14_gram5_run : box12313_14_gram4_left.bind (run row12313Orientation.signs 69 0x32a953b8a9b743b7b49774a6b29597b492a3403121304310321085b964b9403121304310321032a993b8a9b7a3b743b7b497b39797b4b97492a3403121303210b49774a62130321064b932a993b8a9b7a3b743b7b39797b4b97492a321303210b49774a62130321064b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b39792b692b5) = box12313_14_gram5_run64 :=
  run_from_eq row12313Orientation.signs 32 37 0x32a953b8a9b743b7b49774a6b29597b492a3403121304310321085b964b9403121304310321032a993b8a9b7a3b743b7b497b39797b4b97492a3403121303210b49774a62130321064b932a993b8a9b7a3b743b7b39797b4b97492a321303210b49774a62130321064b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b39792b692b5 box12313_14_gram5_run0_eq (run_from_eq row12313Orientation.signs 32 5 0x32a953b8a9b743b7b49774a6b29597b492a3403121304310321085b964b9403121304310321032a993b8a9b7a3b743b7b497b39797b4b97492a3403121303210b49774a62130321064b9 box12313_14_gram5_run32_eq (box12313_14_gram5_run64_eq))

private def box12313_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram5_run64 0 0 6 11 (-72029283308754) false).map Grid.toRows)
private def box12313_14_gram5_left : Option (Grid 12) := box12313_14_gram5_leftRows.map Grid.ofRows
private theorem box12313_14_gram5_left_eq : splitChild? row12313Orientation.signs box12313_14_gram5_run64 0 0 6 11 (-72029283308754) false = box12313_14_gram5_left := by decide +kernel

private def box12313_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram5_run64 0 0 6 11 (-72029283308754) true).map Grid.toRows)
private def box12313_14_gram5_right : Option (Grid 12) := box12313_14_gram5_rightRows.map Grid.ofRows
private theorem box12313_14_gram5_right_eq : splitChild? row12313Orientation.signs box12313_14_gram5_run64 0 0 6 11 (-72029283308754) true = box12313_14_gram5_right := by decide +kernel

private def box12313_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram5_left.bind (run row12313Orientation.signs 18 0x41b774a6b195b194519491749143b14251424321213064b942b932a9b197a9b692b64296))).map Grid.toRows)
private def box12313_14_gram6_run0 : Option (Grid 12) := box12313_14_gram6_run0Rows.map Grid.ofRows
private theorem box12313_14_gram6_run0_eq : (box12313_14_gram5_left.bind (run row12313Orientation.signs 18 0x41b774a6b195b194519491749143b14251424321213064b942b932a9b197a9b692b64296)) = box12313_14_gram6_run0 := by decide +kernel

private theorem box12313_14_gram6_run : box12313_14_gram5_left.bind (run row12313Orientation.signs 18 0x41b774a6b195b194519491749143b14251424321213064b942b932a9b197a9b692b64296) = box12313_14_gram6_run0 :=
  box12313_14_gram6_run0_eq

def box12313_14_gram6 : Tree 12 := .close 18 0x41b774a6b195b194519491749143b14251424321213064b942b932a9b197a9b692b64296
private theorem box12313_14_gram6_checked : box12313_14_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_14_gram6_run (by decide +kernel)

private def box12313_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram5_right.bind (run row12313Orientation.signs 32 0x829585a392a382a3a593a29393a2a3925342a93232414321324021304320321085b953a832a8a9b7a3b75397a7b682b642b6429642b5b295829597b4b97492a3a5b24031213043103210))).map Grid.toRows)
private def box12313_14_gram7_run0 : Option (Grid 12) := box12313_14_gram7_run0Rows.map Grid.ofRows
private theorem box12313_14_gram7_run0_eq : (box12313_14_gram5_right.bind (run row12313Orientation.signs 32 0x829585a392a382a3a593a29393a2a3925342a93232414321324021304320321085b953a832a8a9b7a3b75397a7b682b642b6429642b5b295829597b4b97492a3a5b24031213043103210)) = box12313_14_gram7_run0 := by decide +kernel

private def box12313_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram7_run0.bind (run row12313Orientation.signs 5 0x829585a392a382a3a593))).map Grid.toRows)
private def box12313_14_gram7_run32 : Option (Grid 12) := box12313_14_gram7_run32Rows.map Grid.ofRows
private theorem box12313_14_gram7_run32_eq : (box12313_14_gram7_run0.bind (run row12313Orientation.signs 5 0x829585a392a382a3a593)) = box12313_14_gram7_run32 := by decide +kernel

private theorem box12313_14_gram7_run : box12313_14_gram5_right.bind (run row12313Orientation.signs 37 0x829585a392a382a3a593a29393a2a3925342a93232414321324021304320321085b953a832a8a9b7a3b75397a7b682b642b6429642b5b295829597b4b97492a3a5b24031213043103210) = box12313_14_gram7_run32 :=
  run_from_eq row12313Orientation.signs 32 5 0x829585a392a382a3a593a29393a2a3925342a93232414321324021304320321085b953a832a8a9b7a3b75397a7b682b642b6429642b5b295829597b4b97492a3a5b24031213043103210 box12313_14_gram7_run0_eq (box12313_14_gram7_run32_eq)

def box12313_14_gram7 : Tree 12 := .close 37 0x829585a392a382a3a593a29393a2a3925342a93232414321324021304320321085b953a832a8a9b7a3b75397a7b682b642b6429642b5b295829597b4b97492a3a5b24031213043103210
private theorem box12313_14_gram7_checked : box12313_14_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_14_gram7_run (by decide +kernel)

def box12313_14_gram5 : Tree 12 := .split 69 0x32a953b8a9b743b7b49774a6b29597b492a3403121304310321085b964b9403121304310321032a993b8a9b7a3b743b7b497b39797b4b97492a3403121303210b49774a62130321064b932a993b8a9b7a3b743b7b39797b4b97492a321303210b49774a62130321064b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b39792b692b5 6 11 (-72029283308754) box12313_14_gram6 box12313_14_gram7
private theorem box12313_14_gram5_checked : box12313_14_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_14_gram5_run box12313_14_gram5_left_eq box12313_14_gram5_right_eq box12313_14_gram6_checked box12313_14_gram7_checked

private theorem box12313_14_gram8_run : box12313_14_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_14_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_14_gram4_right

private def box12313_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram4_right 0 0 6 11 (-72029283308754) false).map Grid.toRows)
private def box12313_14_gram8_left : Option (Grid 12) := box12313_14_gram8_leftRows.map Grid.ofRows
private theorem box12313_14_gram8_left_eq : splitChild? row12313Orientation.signs box12313_14_gram4_right 0 0 6 11 (-72029283308754) false = box12313_14_gram8_left := by decide +kernel

private def box12313_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram4_right 0 0 6 11 (-72029283308754) true).map Grid.toRows)
private def box12313_14_gram8_right : Option (Grid 12) := box12313_14_gram8_rightRows.map Grid.ofRows
private theorem box12313_14_gram8_right_eq : splitChild? row12313Orientation.signs box12313_14_gram4_right 0 0 6 11 (-72029283308754) true = box12313_14_gram8_right := by decide +kernel

private def box12313_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram8_left.bind (run row12313Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12313_14_gram9_run0 : Option (Grid 12) := box12313_14_gram9_run0Rows.map Grid.ofRows
private theorem box12313_14_gram9_run0_eq : (box12313_14_gram8_left.bind (run row12313Orientation.signs 1 0xb386)) = box12313_14_gram9_run0 := by decide +kernel

private theorem box12313_14_gram9_run : box12313_14_gram8_left.bind (run row12313Orientation.signs 1 0xb386) = box12313_14_gram9_run0 :=
  box12313_14_gram9_run0_eq

private def box12313_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram9_run0 0 0 9 11 (-71334599095633) false).map Grid.toRows)
private def box12313_14_gram9_left : Option (Grid 12) := box12313_14_gram9_leftRows.map Grid.ofRows
private theorem box12313_14_gram9_left_eq : splitChild? row12313Orientation.signs box12313_14_gram9_run0 0 0 9 11 (-71334599095633) false = box12313_14_gram9_left := by decide +kernel

private def box12313_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram9_run0 0 0 9 11 (-71334599095633) true).map Grid.toRows)
private def box12313_14_gram9_right : Option (Grid 12) := box12313_14_gram9_rightRows.map Grid.ofRows
private theorem box12313_14_gram9_right_eq : splitChild? row12313Orientation.signs box12313_14_gram9_run0 0 0 9 11 (-71334599095633) true = box12313_14_gram9_right := by decide +kernel

private def box12313_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram9_left.bind (run row12313Orientation.signs 3 0x829585b992b6))).map Grid.toRows)
private def box12313_14_gram10_run0 : Option (Grid 12) := box12313_14_gram10_run0Rows.map Grid.ofRows
private theorem box12313_14_gram10_run0_eq : (box12313_14_gram9_left.bind (run row12313Orientation.signs 3 0x829585b992b6)) = box12313_14_gram10_run0 := by decide +kernel

private theorem box12313_14_gram10_run : box12313_14_gram9_left.bind (run row12313Orientation.signs 3 0x829585b992b6) = box12313_14_gram10_run0 :=
  box12313_14_gram10_run0_eq

private def box12313_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram10_run0 0 0 6 11 (-93654743833776) false).map Grid.toRows)
private def box12313_14_gram10_left : Option (Grid 12) := box12313_14_gram10_leftRows.map Grid.ofRows
private theorem box12313_14_gram10_left_eq : splitChild? row12313Orientation.signs box12313_14_gram10_run0 0 0 6 11 (-93654743833776) false = box12313_14_gram10_left := by decide +kernel

private def box12313_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram10_run0 0 0 6 11 (-93654743833776) true).map Grid.toRows)
private def box12313_14_gram10_right : Option (Grid 12) := box12313_14_gram10_rightRows.map Grid.ofRows
private theorem box12313_14_gram10_right_eq : splitChild? row12313Orientation.signs box12313_14_gram10_run0 0 0 6 11 (-93654743833776) true = box12313_14_gram10_right := by decide +kernel

private def box12313_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram10_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386))).map Grid.toRows)
private def box12313_14_gram11_run0 : Option (Grid 12) := box12313_14_gram11_run0Rows.map Grid.ofRows
private theorem box12313_14_gram11_run0_eq : (box12313_14_gram10_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386)) = box12313_14_gram11_run0 := by decide +kernel

private theorem box12313_14_gram11_run : box12313_14_gram10_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386) = box12313_14_gram11_run0 :=
  box12313_14_gram11_run0_eq

private def box12313_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram11_run0 0 0 9 11 (-92612717514094) false).map Grid.toRows)
private def box12313_14_gram11_left : Option (Grid 12) := box12313_14_gram11_leftRows.map Grid.ofRows
private theorem box12313_14_gram11_left_eq : splitChild? row12313Orientation.signs box12313_14_gram11_run0 0 0 9 11 (-92612717514094) false = box12313_14_gram11_left := by decide +kernel

private def box12313_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram11_run0 0 0 9 11 (-92612717514094) true).map Grid.toRows)
private def box12313_14_gram11_right : Option (Grid 12) := box12313_14_gram11_rightRows.map Grid.ofRows
private theorem box12313_14_gram11_right_eq : splitChild? row12313Orientation.signs box12313_14_gram11_run0 0 0 9 11 (-92612717514094) true = box12313_14_gram11_right := by decide +kernel

private def box12313_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram11_left.bind (run row12313Orientation.signs 32 0xb176b1a461a47194b17491b2b1a2a142a13261324271324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6b295))).map Grid.toRows)
private def box12313_14_gram12_run0 : Option (Grid 12) := box12313_14_gram12_run0Rows.map Grid.ofRows
private theorem box12313_14_gram12_run0_eq : (box12313_14_gram11_left.bind (run row12313Orientation.signs 32 0xb176b1a461a47194b17491b2b1a2a142a13261324271324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6b295)) = box12313_14_gram12_run0 := by decide +kernel

private def box12313_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram12_run0.bind (run row12313Orientation.signs 3 0xb176b1a461a4))).map Grid.toRows)
private def box12313_14_gram12_run32 : Option (Grid 12) := box12313_14_gram12_run32Rows.map Grid.ofRows
private theorem box12313_14_gram12_run32_eq : (box12313_14_gram12_run0.bind (run row12313Orientation.signs 3 0xb176b1a461a4)) = box12313_14_gram12_run32 := by decide +kernel

private theorem box12313_14_gram12_run : box12313_14_gram11_left.bind (run row12313Orientation.signs 35 0xb176b1a461a47194b17491b2b1a2a142a13261324271324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6b295) = box12313_14_gram12_run32 :=
  run_from_eq row12313Orientation.signs 32 3 0xb176b1a461a47194b17491b2b1a2a142a13261324271324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6b295 box12313_14_gram12_run0_eq (box12313_14_gram12_run32_eq)

def box12313_14_gram12 : Tree 12 := .close 35 0xb176b1a461a47194b17491b2b1a2a142a13261324271324174212130321032b843b7a2b672b6b4a674a64296b29582956194213085b974b964b972a932b8b197a9b692b6b295
private theorem box12313_14_gram12_checked : box12313_14_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_14_gram12_run (by decide +kernel)

private def box12313_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b8829585b974b964b9))).map Grid.toRows)
private def box12313_14_gram13_run0 : Option (Grid 12) := box12313_14_gram13_run0Rows.map Grid.ofRows
private theorem box12313_14_gram13_run0_eq : (box12313_14_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b8829585b974b964b9)) = box12313_14_gram13_run0 := by decide +kernel

private theorem box12313_14_gram13_run : box12313_14_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b8829585b974b964b9) = box12313_14_gram13_run0 :=
  box12313_14_gram13_run0_eq

private def box12313_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram13_run0 0 0 6 11 (-104467474096287) false).map Grid.toRows)
private def box12313_14_gram13_left : Option (Grid 12) := box12313_14_gram13_leftRows.map Grid.ofRows
private theorem box12313_14_gram13_left_eq : splitChild? row12313Orientation.signs box12313_14_gram13_run0 0 0 6 11 (-104467474096287) false = box12313_14_gram13_left := by decide +kernel

private def box12313_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram13_run0 0 0 6 11 (-104467474096287) true).map Grid.toRows)
private def box12313_14_gram13_right : Option (Grid 12) := box12313_14_gram13_rightRows.map Grid.ofRows
private theorem box12313_14_gram13_right_eq : splitChild? row12313Orientation.signs box12313_14_gram13_run0 0 0 6 11 (-104467474096287) true = box12313_14_gram13_right := by decide +kernel

private def box12313_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram13_left.bind (run row12313Orientation.signs 20 0x71424271724174212130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b3863210))).map Grid.toRows)
private def box12313_14_gram14_run0 : Option (Grid 12) := box12313_14_gram14_run0Rows.map Grid.ofRows
private theorem box12313_14_gram14_run0_eq : (box12313_14_gram13_left.bind (run row12313Orientation.signs 20 0x71424271724174212130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b3863210)) = box12313_14_gram14_run0 := by decide +kernel

private theorem box12313_14_gram14_run : box12313_14_gram13_left.bind (run row12313Orientation.signs 20 0x71424271724174212130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b3863210) = box12313_14_gram14_run0 :=
  box12313_14_gram14_run0_eq

def box12313_14_gram14 : Tree 12 := .close 20 0x71424271724174212130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b3863210
private theorem box12313_14_gram14_checked : box12313_14_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_14_gram14_run (by decide +kernel)

private def box12313_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram13_right.bind (run row12313Orientation.signs 17 0x403132102130321043752130321032b887a674a6b2952130a3b7a7b692b672b63210))).map Grid.toRows)
private def box12313_14_gram15_run0 : Option (Grid 12) := box12313_14_gram15_run0Rows.map Grid.ofRows
private theorem box12313_14_gram15_run0_eq : (box12313_14_gram13_right.bind (run row12313Orientation.signs 17 0x403132102130321043752130321032b887a674a6b2952130a3b7a7b692b672b63210)) = box12313_14_gram15_run0 := by decide +kernel

private theorem box12313_14_gram15_run : box12313_14_gram13_right.bind (run row12313Orientation.signs 17 0x403132102130321043752130321032b887a674a6b2952130a3b7a7b692b672b63210) = box12313_14_gram15_run0 :=
  box12313_14_gram15_run0_eq

private def box12313_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram15_run0 0 0 9 11 (-81973658304864) false).map Grid.toRows)
private def box12313_14_gram15_left : Option (Grid 12) := box12313_14_gram15_leftRows.map Grid.ofRows
private theorem box12313_14_gram15_left_eq : splitChild? row12313Orientation.signs box12313_14_gram15_run0 0 0 9 11 (-81973658304864) false = box12313_14_gram15_left := by decide +kernel

private def box12313_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram15_run0 0 0 9 11 (-81973658304864) true).map Grid.toRows)
private def box12313_14_gram15_right : Option (Grid 12) := box12313_14_gram15_rightRows.map Grid.ofRows
private theorem box12313_14_gram15_right_eq : splitChild? row12313Orientation.signs box12313_14_gram15_run0 0 0 9 11 (-81973658304864) true = box12313_14_gram15_right := by decide +kernel

private def box12313_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram15_left.bind (run row12313Orientation.signs 32 0xb17671a5b195a1b491b461a4b1745174a5b2b4a2b1a2a14271425142a1324271742142802130321084b954b932b8a2b672b6b4a674a64296b2958295846540312130431085b965b974b964b972a932b8b197a9b692b6b29540314310))).map Grid.toRows)
private def box12313_14_gram16_run0 : Option (Grid 12) := box12313_14_gram16_run0Rows.map Grid.ofRows
private theorem box12313_14_gram16_run0_eq : (box12313_14_gram15_left.bind (run row12313Orientation.signs 32 0xb17671a5b195a1b491b461a4b1745174a5b2b4a2b1a2a14271425142a1324271742142802130321084b954b932b8a2b672b6b4a674a64296b2958295846540312130431085b965b974b964b972a932b8b197a9b692b6b29540314310)) = box12313_14_gram16_run0 := by decide +kernel

private def box12313_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram16_run0.bind (run row12313Orientation.signs 14 0xb17671a5b195a1b491b461a4b1745174a5b2b4a2b1a2a14271425142))).map Grid.toRows)
private def box12313_14_gram16_run32 : Option (Grid 12) := box12313_14_gram16_run32Rows.map Grid.ofRows
private theorem box12313_14_gram16_run32_eq : (box12313_14_gram16_run0.bind (run row12313Orientation.signs 14 0xb17671a5b195a1b491b461a4b1745174a5b2b4a2b1a2a14271425142)) = box12313_14_gram16_run32 := by decide +kernel

private theorem box12313_14_gram16_run : box12313_14_gram15_left.bind (run row12313Orientation.signs 46 0xb17671a5b195a1b491b461a4b1745174a5b2b4a2b1a2a14271425142a1324271742142802130321084b954b932b8a2b672b6b4a674a64296b2958295846540312130431085b965b974b964b972a932b8b197a9b692b6b29540314310) = box12313_14_gram16_run32 :=
  run_from_eq row12313Orientation.signs 32 14 0xb17671a5b195a1b491b461a4b1745174a5b2b4a2b1a2a14271425142a1324271742142802130321084b954b932b8a2b672b6b4a674a64296b2958295846540312130431085b965b974b964b972a932b8b197a9b692b6b29540314310 box12313_14_gram16_run0_eq (box12313_14_gram16_run32_eq)

def box12313_14_gram16 : Tree 12 := .close 46 0xb17671a5b195a1b491b461a4b1745174a5b2b4a2b1a2a14271425142a1324271742142802130321084b954b932b8a2b672b6b4a674a64296b2958295846540312130431085b965b974b964b972a932b8b197a9b692b6b29540314310
private theorem box12313_14_gram16_checked : box12313_14_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box12313_14_gram16_run (by decide +kernel)

private def box12313_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram15_right.bind (run row12313Orientation.signs 26 0x519797a69174718381a251a2a1425142213032b8a9b6a8b674a64296b386a2768295729587b986b985b975b974b964b9a9b797b6))).map Grid.toRows)
private def box12313_14_gram17_run0 : Option (Grid 12) := box12313_14_gram17_run0Rows.map Grid.ofRows
private theorem box12313_14_gram17_run0_eq : (box12313_14_gram15_right.bind (run row12313Orientation.signs 26 0x519797a69174718381a251a2a1425142213032b8a9b6a8b674a64296b386a2768295729587b986b985b975b974b964b9a9b797b6)) = box12313_14_gram17_run0 := by decide +kernel

private theorem box12313_14_gram17_run : box12313_14_gram15_right.bind (run row12313Orientation.signs 26 0x519797a69174718381a251a2a1425142213032b8a9b6a8b674a64296b386a2768295729587b986b985b975b974b964b9a9b797b6) = box12313_14_gram17_run0 :=
  box12313_14_gram17_run0_eq

def box12313_14_gram17 : Tree 12 := .close 26 0x519797a69174718381a251a2a1425142213032b8a9b6a8b674a64296b386a2768295729587b986b985b975b974b964b9a9b797b6
private theorem box12313_14_gram17_checked : box12313_14_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_14_gram17_run (by decide +kernel)

def box12313_14_gram15 : Tree 12 := .split 17 0x403132102130321043752130321032b887a674a6b2952130a3b7a7b692b672b63210 9 11 (-81973658304864) box12313_14_gram16 box12313_14_gram17
private theorem box12313_14_gram15_checked : box12313_14_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_14_gram15_run box12313_14_gram15_left_eq box12313_14_gram15_right_eq box12313_14_gram16_checked box12313_14_gram17_checked

def box12313_14_gram13 : Tree 12 := .split 7 0x213053b832b8829585b974b964b9 6 11 (-104467474096287) box12313_14_gram14 box12313_14_gram15
private theorem box12313_14_gram13_checked : box12313_14_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_14_gram13_run box12313_14_gram13_left_eq box12313_14_gram13_right_eq box12313_14_gram14_checked box12313_14_gram15_checked

def box12313_14_gram11 : Tree 12 := .split 7 0xb295a3b763b7a7b692b682b6b386 9 11 (-92612717514094) box12313_14_gram12 box12313_14_gram13
private theorem box12313_14_gram11_checked : box12313_14_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_14_gram11_run box12313_14_gram11_left_eq box12313_14_gram11_right_eq box12313_14_gram12_checked box12313_14_gram13_checked

private def box12313_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram10_right.bind (run row12313Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12313_14_gram18_run0 : Option (Grid 12) := box12313_14_gram18_run0Rows.map Grid.ofRows
private theorem box12313_14_gram18_run0_eq : (box12313_14_gram10_right.bind (run row12313Orientation.signs 1 0xa7b6)) = box12313_14_gram18_run0 := by decide +kernel

private theorem box12313_14_gram18_run : box12313_14_gram10_right.bind (run row12313Orientation.signs 1 0xa7b6) = box12313_14_gram18_run0 :=
  box12313_14_gram18_run0_eq

private def box12313_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram18_run0 0 0 9 11 (-92612717514094) false).map Grid.toRows)
private def box12313_14_gram18_left : Option (Grid 12) := box12313_14_gram18_leftRows.map Grid.ofRows
private theorem box12313_14_gram18_left_eq : splitChild? row12313Orientation.signs box12313_14_gram18_run0 0 0 9 11 (-92612717514094) false = box12313_14_gram18_left := by decide +kernel

private def box12313_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram18_run0 0 0 9 11 (-92612717514094) true).map Grid.toRows)
private def box12313_14_gram18_right : Option (Grid 12) := box12313_14_gram18_rightRows.map Grid.ofRows
private theorem box12313_14_gram18_right_eq : splitChild? row12313Orientation.signs box12313_14_gram18_run0 0 0 9 11 (-92612717514094) true = box12313_14_gram18_right := by decide +kernel

private def box12313_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram18_left.bind (run row12313Orientation.signs 12 0x213032a8b49774a64296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_14_gram19_run0 : Option (Grid 12) := box12313_14_gram19_run0Rows.map Grid.ofRows
private theorem box12313_14_gram19_run0_eq : (box12313_14_gram18_left.bind (run row12313Orientation.signs 12 0x213032a8b49774a64296b295829585b964b9a3b7b39792b6)) = box12313_14_gram19_run0 := by decide +kernel

private theorem box12313_14_gram19_run : box12313_14_gram18_left.bind (run row12313Orientation.signs 12 0x213032a8b49774a64296b295829585b964b9a3b7b39792b6) = box12313_14_gram19_run0 :=
  box12313_14_gram19_run0_eq

private def box12313_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram19_run0 0 0 6 11 (-82842013571265) false).map Grid.toRows)
private def box12313_14_gram19_left : Option (Grid 12) := box12313_14_gram19_leftRows.map Grid.ofRows
private theorem box12313_14_gram19_left_eq : splitChild? row12313Orientation.signs box12313_14_gram19_run0 0 0 6 11 (-82842013571265) false = box12313_14_gram19_left := by decide +kernel

private def box12313_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram19_run0 0 0 6 11 (-82842013571265) true).map Grid.toRows)
private def box12313_14_gram19_right : Option (Grid 12) := box12313_14_gram19_rightRows.map Grid.ofRows
private theorem box12313_14_gram19_right_eq : splitChild? row12313Orientation.signs box12313_14_gram19_run0 0 0 6 11 (-82842013571265) true = box12313_14_gram19_right := by decide +kernel

private def box12313_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram19_left.bind (run row12313Orientation.signs 32 0x71b4b174b4a2b1a2b182a142714242717421213032a8b183a8b281a2a3212130321032a8a276a1422130321032a8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b6))).map Grid.toRows)
private def box12313_14_gram20_run0 : Option (Grid 12) := box12313_14_gram20_run0Rows.map Grid.ofRows
private theorem box12313_14_gram20_run0_eq : (box12313_14_gram19_left.bind (run row12313Orientation.signs 32 0x71b4b174b4a2b1a2b182a142714242717421213032a8b183a8b281a2a3212130321032a8a276a1422130321032a8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b6)) = box12313_14_gram20_run0 := by decide +kernel

private def box12313_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram20_run0.bind (run row12313Orientation.signs 5 0x71b4b174b4a2b1a2b182))).map Grid.toRows)
private def box12313_14_gram20_run32 : Option (Grid 12) := box12313_14_gram20_run32Rows.map Grid.ofRows
private theorem box12313_14_gram20_run32_eq : (box12313_14_gram20_run0.bind (run row12313Orientation.signs 5 0x71b4b174b4a2b1a2b182)) = box12313_14_gram20_run32 := by decide +kernel

private theorem box12313_14_gram20_run : box12313_14_gram19_left.bind (run row12313Orientation.signs 37 0x71b4b174b4a2b1a2b182a142714242717421213032a8b183a8b281a2a3212130321032a8a276a1422130321032a8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b6) = box12313_14_gram20_run32 :=
  run_from_eq row12313Orientation.signs 32 5 0x71b4b174b4a2b1a2b182a142714242717421213032a8b183a8b281a2a3212130321032a8a276a1422130321032a8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b6 box12313_14_gram20_run0_eq (box12313_14_gram20_run32_eq)

def box12313_14_gram20 : Tree 12 := .close 37 0x71b4b174b4a2b1a2b182a142714242717421213032a8b183a8b281a2a3212130321032a8a276a1422130321032a8a2b672b674a64296b295213072ba64b932a8a3b7a7b6a2b692b682b6
private theorem box12313_14_gram20_checked : box12313_14_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box12313_14_gram20_run (by decide +kernel)

private def box12313_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram19_right.bind (run row12313Orientation.signs 27 0x321032a8a3b7217661a4b3a2a142a132a3212130321032a8a276a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210))).map Grid.toRows)
private def box12313_14_gram21_run0 : Option (Grid 12) := box12313_14_gram21_run0Rows.map Grid.ofRows
private theorem box12313_14_gram21_run0_eq : (box12313_14_gram19_right.bind (run row12313Orientation.signs 27 0x321032a8a3b7217661a4b3a2a142a132a3212130321032a8a276a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210)) = box12313_14_gram21_run0 := by decide +kernel

private theorem box12313_14_gram21_run : box12313_14_gram19_right.bind (run row12313Orientation.signs 27 0x321032a8a3b7217661a4b3a2a142a132a3212130321032a8a276a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210) = box12313_14_gram21_run0 :=
  box12313_14_gram21_run0_eq

def box12313_14_gram21 : Tree 12 := .close 27 0x321032a8a3b7217661a4b3a2a142a132a3212130321032a8a276a142a3212130321072b6a142213072ba32a8a3b7a7b6a2b642b63210
private theorem box12313_14_gram21_checked : box12313_14_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box12313_14_gram21_run (by decide +kernel)

def box12313_14_gram19 : Tree 12 := .split 12 0x213032a8b49774a64296b295829585b964b9a3b7b39792b6 6 11 (-82842013571265) box12313_14_gram20 box12313_14_gram21
private theorem box12313_14_gram19_checked : box12313_14_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box12313_14_gram19_run box12313_14_gram19_left_eq box12313_14_gram19_right_eq box12313_14_gram20_checked box12313_14_gram21_checked

private def box12313_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram18_right.bind (run row12313Orientation.signs 5 0x87a6829586b985b974b9))).map Grid.toRows)
private def box12313_14_gram22_run0 : Option (Grid 12) := box12313_14_gram22_run0Rows.map Grid.ofRows
private theorem box12313_14_gram22_run0_eq : (box12313_14_gram18_right.bind (run row12313Orientation.signs 5 0x87a6829586b985b974b9)) = box12313_14_gram22_run0 := by decide +kernel

private theorem box12313_14_gram22_run : box12313_14_gram18_right.bind (run row12313Orientation.signs 5 0x87a6829586b985b974b9) = box12313_14_gram22_run0 :=
  box12313_14_gram22_run0_eq

private def box12313_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram22_run0 0 0 6 11 (-82842013571265) false).map Grid.toRows)
private def box12313_14_gram22_left : Option (Grid 12) := box12313_14_gram22_leftRows.map Grid.ofRows
private theorem box12313_14_gram22_left_eq : splitChild? row12313Orientation.signs box12313_14_gram22_run0 0 0 6 11 (-82842013571265) false = box12313_14_gram22_left := by decide +kernel

private def box12313_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram22_run0 0 0 6 11 (-82842013571265) true).map Grid.toRows)
private def box12313_14_gram22_right : Option (Grid 12) := box12313_14_gram22_rightRows.map Grid.ofRows
private theorem box12313_14_gram22_right_eq : splitChild? row12313Orientation.signs box12313_14_gram22_run0 0 0 6 11 (-82842013571265) true = box12313_14_gram22_right := by decide +kernel

private def box12313_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram22_left.bind (run row12313Orientation.signs 9 0x3210213032a8a9b7a3b7a8b6a7b697b692b6))).map Grid.toRows)
private def box12313_14_gram23_run0 : Option (Grid 12) := box12313_14_gram23_run0Rows.map Grid.ofRows
private theorem box12313_14_gram23_run0_eq : (box12313_14_gram22_left.bind (run row12313Orientation.signs 9 0x3210213032a8a9b7a3b7a8b6a7b697b692b6)) = box12313_14_gram23_run0 := by decide +kernel

private theorem box12313_14_gram23_run : box12313_14_gram22_left.bind (run row12313Orientation.signs 9 0x3210213032a8a9b7a3b7a8b6a7b697b692b6) = box12313_14_gram23_run0 :=
  box12313_14_gram23_run0_eq

private def box12313_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram23_run0 0 0 9 11 (-81973658304864) false).map Grid.toRows)
private def box12313_14_gram23_left : Option (Grid 12) := box12313_14_gram23_leftRows.map Grid.ofRows
private theorem box12313_14_gram23_left_eq : splitChild? row12313Orientation.signs box12313_14_gram23_run0 0 0 9 11 (-81973658304864) false = box12313_14_gram23_left := by decide +kernel

private def box12313_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_14_gram23_run0 0 0 9 11 (-81973658304864) true).map Grid.toRows)
private def box12313_14_gram23_right : Option (Grid 12) := box12313_14_gram23_rightRows.map Grid.ofRows
private theorem box12313_14_gram23_right_eq : splitChild? row12313Orientation.signs box12313_14_gram23_run0 0 0 9 11 (-81973658304864) true = box12313_14_gram23_right := by decide +kernel

private def box12313_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram23_left.bind (run row12313Orientation.signs 32 0xb197b1959175519491747183b1a281a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8b197a197a9b697b6a2b692b6b295))).map Grid.toRows)
private def box12313_14_gram24_run0 : Option (Grid 12) := box12313_14_gram24_run0Rows.map Grid.ofRows
private theorem box12313_14_gram24_run0_eq : (box12313_14_gram23_left.bind (run row12313Orientation.signs 32 0xb197b1959175519491747183b1a281a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8b197a197a9b697b6a2b692b6b295)) = box12313_14_gram24_run0 := by decide +kernel

private def box12313_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram24_run0.bind (run row12313Orientation.signs 6 0xb197b1959175519491747183))).map Grid.toRows)
private def box12313_14_gram24_run32 : Option (Grid 12) := box12313_14_gram24_run32Rows.map Grid.ofRows
private theorem box12313_14_gram24_run32_eq : (box12313_14_gram24_run0.bind (run row12313Orientation.signs 6 0xb197b1959175519491747183)) = box12313_14_gram24_run32 := by decide +kernel

private theorem box12313_14_gram24_run : box12313_14_gram23_left.bind (run row12313Orientation.signs 38 0xb197b1959175519491747183b1a281a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8b197a197a9b697b6a2b692b6b295) = box12313_14_gram24_run32 :=
  run_from_eq row12313Orientation.signs 32 6 0xb197b1959175519491747183b1a281a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8b197a197a9b697b6a2b692b6b295 box12313_14_gram24_run0_eq (box12313_14_gram24_run32_eq)

def box12313_14_gram24 : Tree 12 := .close 38 0xb197b1959175519491747183b1a281a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8b197a197a9b697b6a2b692b6b295
private theorem box12313_14_gram24_checked : box12313_14_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box12313_14_gram24_run (by decide +kernel)

private def box12313_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram23_right.bind (run row12313Orientation.signs 24 0x917551949174718381a2a1425142213087b975b932a8a3b7a8b697a674a6a2964296b386829586b985b964b964a9a9b6))).map Grid.toRows)
private def box12313_14_gram25_run0 : Option (Grid 12) := box12313_14_gram25_run0Rows.map Grid.ofRows
private theorem box12313_14_gram25_run0_eq : (box12313_14_gram23_right.bind (run row12313Orientation.signs 24 0x917551949174718381a2a1425142213087b975b932a8a3b7a8b697a674a6a2964296b386829586b985b964b964a9a9b6)) = box12313_14_gram25_run0 := by decide +kernel

private theorem box12313_14_gram25_run : box12313_14_gram23_right.bind (run row12313Orientation.signs 24 0x917551949174718381a2a1425142213087b975b932a8a3b7a8b697a674a6a2964296b386829586b985b964b964a9a9b6) = box12313_14_gram25_run0 :=
  box12313_14_gram25_run0_eq

def box12313_14_gram25 : Tree 12 := .close 24 0x917551949174718381a2a1425142213087b975b932a8a3b7a8b697a674a6a2964296b386829586b985b964b964a9a9b6
private theorem box12313_14_gram25_checked : box12313_14_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box12313_14_gram25_run (by decide +kernel)

def box12313_14_gram23 : Tree 12 := .split 9 0x3210213032a8a9b7a3b7a8b6a7b697b692b6 9 11 (-81973658304864) box12313_14_gram24 box12313_14_gram25
private theorem box12313_14_gram23_checked : box12313_14_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box12313_14_gram23_run box12313_14_gram23_left_eq box12313_14_gram23_right_eq box12313_14_gram24_checked box12313_14_gram25_checked

private def box12313_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram22_right.bind (run row12313Orientation.signs 32 0x219691a461a4a19491a6a19691a461a46152a142425121303210a19751975194917491a421303210a19791a4a19791a4a19791a45142a1322130321097a674a6429642a521303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6))).map Grid.toRows)
private def box12313_14_gram26_run0 : Option (Grid 12) := box12313_14_gram26_run0Rows.map Grid.ofRows
private theorem box12313_14_gram26_run0_eq : (box12313_14_gram22_right.bind (run row12313Orientation.signs 32 0x219691a461a4a19491a6a19691a461a46152a142425121303210a19751975194917491a421303210a19791a4a19791a4a19791a45142a1322130321097a674a6429642a521303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6)) = box12313_14_gram26_run0 := by decide +kernel

private def box12313_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram26_run0.bind (run row12313Orientation.signs 22 0x219691a461a4a19491a6a19691a461a46152a142425121303210a19751975194917491a421303210a19791a4))).map Grid.toRows)
private def box12313_14_gram26_run32 : Option (Grid 12) := box12313_14_gram26_run32Rows.map Grid.ofRows
private theorem box12313_14_gram26_run32_eq : (box12313_14_gram26_run0.bind (run row12313Orientation.signs 22 0x219691a461a4a19491a6a19691a461a46152a142425121303210a19751975194917491a421303210a19791a4)) = box12313_14_gram26_run32 := by decide +kernel

private theorem box12313_14_gram26_run : box12313_14_gram22_right.bind (run row12313Orientation.signs 54 0x219691a461a4a19491a6a19691a461a46152a142425121303210a19751975194917491a421303210a19791a4a19791a4a19791a45142a1322130321097a674a6429642a521303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6) = box12313_14_gram26_run32 :=
  run_from_eq row12313Orientation.signs 32 22 0x219691a461a4a19491a6a19691a461a46152a142425121303210a19751975194917491a421303210a19791a4a19791a4a19791a45142a1322130321097a674a6429642a521303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6 box12313_14_gram26_run0_eq (box12313_14_gram26_run32_eq)

def box12313_14_gram26 : Tree 12 := .close 54 0x219691a461a4a19491a6a19691a461a46152a142425121303210a19751975194917491a421303210a19791a4a19791a4a19791a45142a1322130321097a674a6429642a521303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6
private theorem box12313_14_gram26_checked : box12313_14_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box12313_14_gram26_run (by decide +kernel)

def box12313_14_gram22 : Tree 12 := .split 5 0x87a6829586b985b974b9 6 11 (-82842013571265) box12313_14_gram23 box12313_14_gram26
private theorem box12313_14_gram22_checked : box12313_14_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box12313_14_gram22_run box12313_14_gram22_left_eq box12313_14_gram22_right_eq box12313_14_gram23_checked box12313_14_gram26_checked

def box12313_14_gram18 : Tree 12 := .split 1 0xa7b6 9 11 (-92612717514094) box12313_14_gram19 box12313_14_gram22
private theorem box12313_14_gram18_checked : box12313_14_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_14_gram18_run box12313_14_gram18_left_eq box12313_14_gram18_right_eq box12313_14_gram19_checked box12313_14_gram22_checked

def box12313_14_gram10 : Tree 12 := .split 3 0x829585b992b6 6 11 (-93654743833776) box12313_14_gram11 box12313_14_gram18
private theorem box12313_14_gram10_checked : box12313_14_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_14_gram10_run box12313_14_gram10_left_eq box12313_14_gram10_right_eq box12313_14_gram11_checked box12313_14_gram18_checked

private def box12313_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram9_right.bind (run row12313Orientation.signs 2 0xb89585b9))).map Grid.toRows)
private def box12313_14_gram27_run0 : Option (Grid 12) := box12313_14_gram27_run0Rows.map Grid.ofRows
private theorem box12313_14_gram27_run0_eq : (box12313_14_gram9_right.bind (run row12313Orientation.signs 2 0xb89585b9)) = box12313_14_gram27_run0 := by decide +kernel

private theorem box12313_14_gram27_run : box12313_14_gram9_right.bind (run row12313Orientation.signs 2 0xb89585b9) = box12313_14_gram27_run0 :=
  box12313_14_gram27_run0_eq

def box12313_14_gram27 : Tree 12 := .close 2 0xb89585b9
private theorem box12313_14_gram27_checked : box12313_14_gram27.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_14_gram27_run (by decide +kernel)

def box12313_14_gram9 : Tree 12 := .split 1 0xb386 9 11 (-71334599095633) box12313_14_gram10 box12313_14_gram27
private theorem box12313_14_gram9_checked : box12313_14_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_14_gram9_run box12313_14_gram9_left_eq box12313_14_gram9_right_eq box12313_14_gram10_checked box12313_14_gram27_checked

private def box12313_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_14_gram8_right.bind (run row12313Orientation.signs 3 0xa7b6b6a7a7b6))).map Grid.toRows)
private def box12313_14_gram28_run0 : Option (Grid 12) := box12313_14_gram28_run0Rows.map Grid.ofRows
private theorem box12313_14_gram28_run0_eq : (box12313_14_gram8_right.bind (run row12313Orientation.signs 3 0xa7b6b6a7a7b6)) = box12313_14_gram28_run0 := by decide +kernel

private theorem box12313_14_gram28_run : box12313_14_gram8_right.bind (run row12313Orientation.signs 3 0xa7b6b6a7a7b6) = box12313_14_gram28_run0 :=
  box12313_14_gram28_run0_eq

def box12313_14_gram28 : Tree 12 := .close 3 0xa7b6b6a7a7b6
private theorem box12313_14_gram28_checked : box12313_14_gram28.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box12313_14_gram28_run (by decide +kernel)

def box12313_14_gram8 : Tree 12 := .split 0 0x0 6 11 (-72029283308754) box12313_14_gram9 box12313_14_gram28
private theorem box12313_14_gram8_checked : box12313_14_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_14_gram8_run box12313_14_gram8_left_eq box12313_14_gram8_right_eq box12313_14_gram9_checked box12313_14_gram28_checked

def box12313_14_gram4 : Tree 12 := .split 0 0x0 9 11 (-113890835932555) box12313_14_gram5 box12313_14_gram8
private theorem box12313_14_gram4_checked : box12313_14_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_14_gram4_run box12313_14_gram4_left_eq box12313_14_gram4_right_eq box12313_14_gram5_checked box12313_14_gram8_checked

def box12313_14_gram0 : Tree 12 := .split 3 0x3210a3862130 6 11 (-115280204358798) box12313_14_gram1 box12313_14_gram4
private theorem box12313_14_gram0_checked : box12313_14_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_14_start = true :=
  Tree.checkToFrom_split_eq box12313_14_gram0_run box12313_14_gram0_left_eq box12313_14_gram0_right_eq box12313_14_gram1_checked box12313_14_gram4_checked

def box12313_14 : CoherenceTree 12 := .box box12313_14_gram0

theorem box12313_14_checked : box12313_14.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12313_14_gram0)
    box12313_14_start_eq box12313_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
