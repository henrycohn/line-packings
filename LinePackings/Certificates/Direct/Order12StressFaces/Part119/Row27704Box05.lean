module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27704_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27704_5_start : Option (Grid 12) := box27704_5_startRows.map Grid.ofRows
private theorem box27704_5_start_eq : (some (angleStart row27704Pattern row27704Cuts (205635062673177, 206004498580110))) = box27704_5_start := by decide +kernel

private def box27704_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_start.bind (run row27704Orientation.signs 8 0x32102130321021303210a6b565b3b963))).map Grid.toRows)
private def box27704_5_gram0_run0 : Option (Grid 12) := box27704_5_gram0_run0Rows.map Grid.ofRows
private theorem box27704_5_gram0_run0_eq : (box27704_5_start.bind (run row27704Orientation.signs 8 0x32102130321021303210a6b565b3b963)) = box27704_5_gram0_run0 := by decide +kernel

private theorem box27704_5_gram0_run : box27704_5_start.bind (run row27704Orientation.signs 8 0x32102130321021303210a6b565b3b963) = box27704_5_gram0_run0 :=
  box27704_5_gram0_run0_eq

private def box27704_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram0_run0 0 0 0 8 (114756288986714) false).map Grid.toRows)
private def box27704_5_gram0_left : Option (Grid 12) := box27704_5_gram0_leftRows.map Grid.ofRows
private theorem box27704_5_gram0_left_eq : splitChild? row27704Orientation.signs box27704_5_gram0_run0 0 0 0 8 (114756288986714) false = box27704_5_gram0_left := by decide +kernel

private def box27704_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram0_run0 0 0 0 8 (114756288986714) true).map Grid.toRows)
private def box27704_5_gram0_right : Option (Grid 12) := box27704_5_gram0_rightRows.map Grid.ofRows
private theorem box27704_5_gram0_right_eq : splitChild? row27704Orientation.signs box27704_5_gram0_run0 0 0 0 8 (114756288986714) true = box27704_5_gram0_right := by decide +kernel

private theorem box27704_5_gram1_run : box27704_5_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_5_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_5_gram0_left

private def box27704_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram0_left 0 0 2 3 (85077629732278) false).map Grid.toRows)
private def box27704_5_gram1_left : Option (Grid 12) := box27704_5_gram1_leftRows.map Grid.ofRows
private theorem box27704_5_gram1_left_eq : splitChild? row27704Orientation.signs box27704_5_gram0_left 0 0 2 3 (85077629732278) false = box27704_5_gram1_left := by decide +kernel

private def box27704_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram0_left 0 0 2 3 (85077629732278) true).map Grid.toRows)
private def box27704_5_gram1_right : Option (Grid 12) := box27704_5_gram1_rightRows.map Grid.ofRows
private theorem box27704_5_gram1_right_eq : splitChild? row27704Orientation.signs box27704_5_gram0_left 0 0 2 3 (85077629732278) true = box27704_5_gram1_right := by decide +kernel

private theorem box27704_5_gram2_run : box27704_5_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_5_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_5_gram1_left

private def box27704_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram1_left 0 0 0 8 (69132184190016) false).map Grid.toRows)
private def box27704_5_gram2_left : Option (Grid 12) := box27704_5_gram2_leftRows.map Grid.ofRows
private theorem box27704_5_gram2_left_eq : splitChild? row27704Orientation.signs box27704_5_gram1_left 0 0 0 8 (69132184190016) false = box27704_5_gram2_left := by decide +kernel

private def box27704_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram1_left 0 0 0 8 (69132184190016) true).map Grid.toRows)
private def box27704_5_gram2_right : Option (Grid 12) := box27704_5_gram2_rightRows.map Grid.ofRows
private theorem box27704_5_gram2_right_eq : splitChild? row27704Orientation.signs box27704_5_gram1_left 0 0 0 8 (69132184190016) true = box27704_5_gram2_right := by decide +kernel

private def box27704_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram2_left.bind (run row27704Orientation.signs 9 0x4081849040818490b098b083408184909180))).map Grid.toRows)
private def box27704_5_gram3_run0 : Option (Grid 12) := box27704_5_gram3_run0Rows.map Grid.ofRows
private theorem box27704_5_gram3_run0_eq : (box27704_5_gram2_left.bind (run row27704Orientation.signs 9 0x4081849040818490b098b083408184909180)) = box27704_5_gram3_run0 := by decide +kernel

private theorem box27704_5_gram3_run : box27704_5_gram2_left.bind (run row27704Orientation.signs 9 0x4081849040818490b098b083408184909180) = box27704_5_gram3_run0 :=
  box27704_5_gram3_run0_eq

private def box27704_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram3_run0 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box27704_5_gram3_left : Option (Grid 12) := box27704_5_gram3_leftRows.map Grid.ofRows
private theorem box27704_5_gram3_left_eq : splitChild? row27704Orientation.signs box27704_5_gram3_run0 0 0 2 3 (52030591984982) false = box27704_5_gram3_left := by decide +kernel

private def box27704_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram3_run0 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box27704_5_gram3_right : Option (Grid 12) := box27704_5_gram3_rightRows.map Grid.ofRows
private theorem box27704_5_gram3_right_eq : splitChild? row27704Orientation.signs box27704_5_gram3_run0 0 0 2 3 (52030591984982) true = box27704_5_gram3_right := by decide +kernel

private def box27704_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram3_left.bind (run row27704Orientation.signs 22 0x40b5b482b4518240541042a75032b481a481a251a1b552b3ba32b132b0324280a28782b652b6b26382302130))).map Grid.toRows)
private def box27704_5_gram4_run0 : Option (Grid 12) := box27704_5_gram4_run0Rows.map Grid.ofRows
private theorem box27704_5_gram4_run0_eq : (box27704_5_gram3_left.bind (run row27704Orientation.signs 22 0x40b5b482b4518240541042a75032b481a481a251a1b552b3ba32b132b0324280a28782b652b6b26382302130)) = box27704_5_gram4_run0 := by decide +kernel

private theorem box27704_5_gram4_run : box27704_5_gram3_left.bind (run row27704Orientation.signs 22 0x40b5b482b4518240541042a75032b481a481a251a1b552b3ba32b132b0324280a28782b652b6b26382302130) = box27704_5_gram4_run0 :=
  box27704_5_gram4_run0_eq

def box27704_5_gram4 : Tree 12 := .close 22 0x40b5b482b4518240541042a75032b481a481a251a1b552b3ba32b132b0324280a28782b652b6b26382302130
private theorem box27704_5_gram4_checked : box27704_5_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram4_run (by decide +kernel)

private def box27704_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram3_right.bind (run row27704Orientation.signs 19 0xa081a0519540a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130))).map Grid.toRows)
private def box27704_5_gram5_run0 : Option (Grid 12) := box27704_5_gram5_run0Rows.map Grid.ofRows
private theorem box27704_5_gram5_run0_eq : (box27704_5_gram3_right.bind (run row27704Orientation.signs 19 0xa081a0519540a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130)) = box27704_5_gram5_run0 := by decide +kernel

private theorem box27704_5_gram5_run : box27704_5_gram3_right.bind (run row27704Orientation.signs 19 0xa081a0519540a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130) = box27704_5_gram5_run0 :=
  box27704_5_gram5_run0_eq

private def box27704_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram5_run0 0 0 0 8 (46320131791667) false).map Grid.toRows)
private def box27704_5_gram5_left : Option (Grid 12) := box27704_5_gram5_leftRows.map Grid.ofRows
private theorem box27704_5_gram5_left_eq : splitChild? row27704Orientation.signs box27704_5_gram5_run0 0 0 0 8 (46320131791667) false = box27704_5_gram5_left := by decide +kernel

private def box27704_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram5_run0 0 0 0 8 (46320131791667) true).map Grid.toRows)
private def box27704_5_gram5_right : Option (Grid 12) := box27704_5_gram5_rightRows.map Grid.ofRows
private theorem box27704_5_gram5_right_eq : splitChild? row27704Orientation.signs box27704_5_gram5_run0 0 0 0 8 (46320131791667) true = box27704_5_gram5_right := by decide +kernel

private def box27704_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram5_left.bind (run row27704Orientation.signs 32 0x842042a782b4a2b842a782b4b453ba21a480438054b8a2b88296a1b5b482b4814281b4518541ba218621849043905410a28782969083a081408192318621849091808230))).map Grid.toRows)
private def box27704_5_gram6_run0 : Option (Grid 12) := box27704_5_gram6_run0Rows.map Grid.ofRows
private theorem box27704_5_gram6_run0_eq : (box27704_5_gram5_left.bind (run row27704Orientation.signs 32 0x842042a782b4a2b842a782b4b453ba21a480438054b8a2b88296a1b5b482b4814281b4518541ba218621849043905410a28782969083a081408192318621849091808230)) = box27704_5_gram6_run0 := by decide +kernel

private def box27704_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram6_run0.bind (run row27704Orientation.signs 2 0x842042a7))).map Grid.toRows)
private def box27704_5_gram6_run32 : Option (Grid 12) := box27704_5_gram6_run32Rows.map Grid.ofRows
private theorem box27704_5_gram6_run32_eq : (box27704_5_gram6_run0.bind (run row27704Orientation.signs 2 0x842042a7)) = box27704_5_gram6_run32 := by decide +kernel

private theorem box27704_5_gram6_run : box27704_5_gram5_left.bind (run row27704Orientation.signs 34 0x842042a782b4a2b842a782b4b453ba21a480438054b8a2b88296a1b5b482b4814281b4518541ba218621849043905410a28782969083a081408192318621849091808230) = box27704_5_gram6_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0x842042a782b4a2b842a782b4b453ba21a480438054b8a2b88296a1b5b482b4814281b4518541ba218621849043905410a28782969083a081408192318621849091808230 box27704_5_gram6_run0_eq (box27704_5_gram6_run32_eq)

def box27704_5_gram6 : Tree 12 := .close 34 0x842042a782b4a2b842a782b4b453ba21a480438054b8a2b88296a1b5b482b4814281b4518541ba218621849043905410a28782969083a081408192318621849091808230
private theorem box27704_5_gram6_checked : box27704_5_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram6_run (by decide +kernel)

private def box27704_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram5_right.bind (run row27704Orientation.signs 32 0xb162b15261526132b2513280824052a842a782a5a274a472a2814281408185418490a480541052a742a7a1b5a095a2748193428140815041ba2195218490a48091809540a095a2749083a2814281a081408195218490a48082308130))).map Grid.toRows)
private def box27704_5_gram7_run0 : Option (Grid 12) := box27704_5_gram7_run0Rows.map Grid.ofRows
private theorem box27704_5_gram7_run0_eq : (box27704_5_gram5_right.bind (run row27704Orientation.signs 32 0xb162b15261526132b2513280824052a842a782a5a274a472a2814281408185418490a480541052a742a7a1b5a095a2748193428140815041ba2195218490a48091809540a095a2749083a2814281a081408195218490a48082308130)) = box27704_5_gram7_run0 := by decide +kernel

private def box27704_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram7_run0.bind (run row27704Orientation.signs 14 0xb162b15261526132b2513280824052a842a782a5a274a472a2814281))).map Grid.toRows)
private def box27704_5_gram7_run32 : Option (Grid 12) := box27704_5_gram7_run32Rows.map Grid.ofRows
private theorem box27704_5_gram7_run32_eq : (box27704_5_gram7_run0.bind (run row27704Orientation.signs 14 0xb162b15261526132b2513280824052a842a782a5a274a472a2814281)) = box27704_5_gram7_run32 := by decide +kernel

private theorem box27704_5_gram7_run : box27704_5_gram5_right.bind (run row27704Orientation.signs 46 0xb162b15261526132b2513280824052a842a782a5a274a472a2814281408185418490a480541052a742a7a1b5a095a2748193428140815041ba2195218490a48091809540a095a2749083a2814281a081408195218490a48082308130) = box27704_5_gram7_run32 :=
  run_from_eq row27704Orientation.signs 32 14 0xb162b15261526132b2513280824052a842a782a5a274a472a2814281408185418490a480541052a742a7a1b5a095a2748193428140815041ba2195218490a48091809540a095a2749083a2814281a081408195218490a48082308130 box27704_5_gram7_run0_eq (box27704_5_gram7_run32_eq)

def box27704_5_gram7 : Tree 12 := .close 46 0xb162b15261526132b2513280824052a842a782a5a274a472a2814281408185418490a480541052a742a7a1b5a095a2748193428140815041ba2195218490a48091809540a095a2749083a2814281a081408195218490a48082308130
private theorem box27704_5_gram7_checked : box27704_5_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram7_run (by decide +kernel)

def box27704_5_gram5 : Tree 12 := .split 19 0xa081a0519540a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130 0 8 (46320131791667) box27704_5_gram6 box27704_5_gram7
private theorem box27704_5_gram5_checked : box27704_5_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram5_run box27704_5_gram5_left_eq box27704_5_gram5_right_eq box27704_5_gram6_checked box27704_5_gram7_checked

def box27704_5_gram3 : Tree 12 := .split 9 0x4081849040818490b098b083408184909180 2 3 (52030591984982) box27704_5_gram4 box27704_5_gram5
private theorem box27704_5_gram3_checked : box27704_5_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram3_run box27704_5_gram3_left_eq box27704_5_gram3_right_eq box27704_5_gram4_checked box27704_5_gram5_checked

private def box27704_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram2_right.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_5_gram8_run0 : Option (Grid 12) := box27704_5_gram8_run0Rows.map Grid.ofRows
private theorem box27704_5_gram8_run0_eq : (box27704_5_gram2_right.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_5_gram8_run0 := by decide +kernel

private theorem box27704_5_gram8_run : box27704_5_gram2_right.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_5_gram8_run0 :=
  box27704_5_gram8_run0_eq

private def box27704_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram8_run0 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box27704_5_gram8_left : Option (Grid 12) := box27704_5_gram8_leftRows.map Grid.ofRows
private theorem box27704_5_gram8_left_eq : splitChild? row27704Orientation.signs box27704_5_gram8_run0 0 0 2 3 (52030591984982) false = box27704_5_gram8_left := by decide +kernel

private def box27704_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram8_run0 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box27704_5_gram8_right : Option (Grid 12) := box27704_5_gram8_rightRows.map Grid.ofRows
private theorem box27704_5_gram8_right_eq : splitChild? row27704Orientation.signs box27704_5_gram8_run0 0 0 2 3 (52030591984982) true = box27704_5_gram8_right := by decide +kernel

private def box27704_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram8_left.bind (run row27704Orientation.signs 12 0xa251a1b55032ba81b05152b3b132b03252b6b26352302130))).map Grid.toRows)
private def box27704_5_gram9_run0 : Option (Grid 12) := box27704_5_gram9_run0Rows.map Grid.ofRows
private theorem box27704_5_gram9_run0_eq : (box27704_5_gram8_left.bind (run row27704Orientation.signs 12 0xa251a1b55032ba81b05152b3b132b03252b6b26352302130)) = box27704_5_gram9_run0 := by decide +kernel

private theorem box27704_5_gram9_run : box27704_5_gram8_left.bind (run row27704Orientation.signs 12 0xa251a1b55032ba81b05152b3b132b03252b6b26352302130) = box27704_5_gram9_run0 :=
  box27704_5_gram9_run0_eq

private def box27704_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram9_run0 0 0 0 8 (91944236588365) false).map Grid.toRows)
private def box27704_5_gram9_left : Option (Grid 12) := box27704_5_gram9_leftRows.map Grid.ofRows
private theorem box27704_5_gram9_left_eq : splitChild? row27704Orientation.signs box27704_5_gram9_run0 0 0 0 8 (91944236588365) false = box27704_5_gram9_left := by decide +kernel

private def box27704_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram9_run0 0 0 0 8 (91944236588365) true).map Grid.toRows)
private def box27704_5_gram9_right : Option (Grid 12) := box27704_5_gram9_rightRows.map Grid.ofRows
private theorem box27704_5_gram9_right_eq : splitChild? row27704Orientation.signs box27704_5_gram9_run0 0 0 0 8 (91944236588365) true = box27704_5_gram9_right := by decide +kernel

private def box27704_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram9_left.bind (run row27704Orientation.signs 32 0x825454b385b284b243b2b482b3825281428185212180b4508240431042a782b4b0845032a48142814081a25184902180b45042a782b4b08452b3b4825032a48152814081a2518541534154b08490b450431042a7b08452b3b4825032b481a481428140815341849043808250541043104081b45185418490541090834081849082308130))).map Grid.toRows)
private def box27704_5_gram10_run0 : Option (Grid 12) := box27704_5_gram10_run0Rows.map Grid.ofRows
private theorem box27704_5_gram10_run0_eq : (box27704_5_gram9_left.bind (run row27704Orientation.signs 32 0x825454b385b284b243b2b482b3825281428185212180b4508240431042a782b4b0845032a48142814081a25184902180b45042a782b4b08452b3b4825032a48152814081a2518541534154b08490b450431042a7b08452b3b4825032b481a481428140815341849043808250541043104081b45185418490541090834081849082308130)) = box27704_5_gram10_run0 := by decide +kernel

private def box27704_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram10_run0.bind (run row27704Orientation.signs 32 0x825454b385b284b243b2b482b3825281428185212180b4508240431042a782b4b0845032a48142814081a25184902180b45042a782b4b08452b3b4825032a48152814081))).map Grid.toRows)
private def box27704_5_gram10_run32 : Option (Grid 12) := box27704_5_gram10_run32Rows.map Grid.ofRows
private theorem box27704_5_gram10_run32_eq : (box27704_5_gram10_run0.bind (run row27704Orientation.signs 32 0x825454b385b284b243b2b482b3825281428185212180b4508240431042a782b4b0845032a48142814081a25184902180b45042a782b4b08452b3b4825032a48152814081)) = box27704_5_gram10_run32 := by decide +kernel

private def box27704_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram10_run32.bind (run row27704Orientation.signs 2 0x825454b3))).map Grid.toRows)
private def box27704_5_gram10_run64 : Option (Grid 12) := box27704_5_gram10_run64Rows.map Grid.ofRows
private theorem box27704_5_gram10_run64_eq : (box27704_5_gram10_run32.bind (run row27704Orientation.signs 2 0x825454b3)) = box27704_5_gram10_run64 := by decide +kernel

private theorem box27704_5_gram10_run : box27704_5_gram9_left.bind (run row27704Orientation.signs 66 0x825454b385b284b243b2b482b3825281428185212180b4508240431042a782b4b0845032a48142814081a25184902180b45042a782b4b08452b3b4825032a48152814081a2518541534154b08490b450431042a7b08452b3b4825032b481a481428140815341849043808250541043104081b45185418490541090834081849082308130) = box27704_5_gram10_run64 :=
  run_from_eq row27704Orientation.signs 32 34 0x825454b385b284b243b2b482b3825281428185212180b4508240431042a782b4b0845032a48142814081a25184902180b45042a782b4b08452b3b4825032a48152814081a2518541534154b08490b450431042a7b08452b3b4825032b481a481428140815341849043808250541043104081b45185418490541090834081849082308130 box27704_5_gram10_run0_eq (run_from_eq row27704Orientation.signs 32 2 0x825454b385b284b243b2b482b3825281428185212180b4508240431042a782b4b0845032a48142814081a25184902180b45042a782b4b08452b3b4825032a48152814081 box27704_5_gram10_run32_eq (box27704_5_gram10_run64_eq))

def box27704_5_gram10 : Tree 12 := .close 66 0x825454b385b284b243b2b482b3825281428185212180b4508240431042a782b4b0845032a48142814081a25184902180b45042a782b4b08452b3b4825032a48152814081a2518541534154b08490b450431042a7b08452b3b4825032b481a481428140815341849043808250541043104081b45185418490541090834081849082308130
private theorem box27704_5_gram10_checked : box27704_5_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram10_run (by decide +kernel)

private def box27704_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram9_right.bind (run row27704Orientation.signs 6 0xb481a4814281408182308130))).map Grid.toRows)
private def box27704_5_gram11_run0 : Option (Grid 12) := box27704_5_gram11_run0Rows.map Grid.ofRows
private theorem box27704_5_gram11_run0_eq : (box27704_5_gram9_right.bind (run row27704Orientation.signs 6 0xb481a4814281408182308130)) = box27704_5_gram11_run0 := by decide +kernel

private theorem box27704_5_gram11_run : box27704_5_gram9_right.bind (run row27704Orientation.signs 6 0xb481a4814281408182308130) = box27704_5_gram11_run0 :=
  box27704_5_gram11_run0_eq

private def box27704_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram11_run0 0 0 2 3 (35507073111334) false).map Grid.toRows)
private def box27704_5_gram11_left : Option (Grid 12) := box27704_5_gram11_leftRows.map Grid.ofRows
private theorem box27704_5_gram11_left_eq : splitChild? row27704Orientation.signs box27704_5_gram11_run0 0 0 2 3 (35507073111334) false = box27704_5_gram11_left := by decide +kernel

private def box27704_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram11_run0 0 0 2 3 (35507073111334) true).map Grid.toRows)
private def box27704_5_gram11_right : Option (Grid 12) := box27704_5_gram11_rightRows.map Grid.ofRows
private theorem box27704_5_gram11_right_eq : splitChild? row27704Orientation.signs box27704_5_gram11_run0 0 0 2 3 (35507073111334) true = box27704_5_gram11_right := by decide +kernel

private def box27704_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram11_left.bind (run row27704Orientation.signs 32 0x82a5a28582b4a27452b342b3b26385b2b482b382a4728532a481a251854142b0b45021505320541042a7a287a2b582b5a1b552b3b263b053b482b132b03250324281b45185415421823052302130))).map Grid.toRows)
private def box27704_5_gram12_run0 : Option (Grid 12) := box27704_5_gram12_run0Rows.map Grid.ofRows
private theorem box27704_5_gram12_run0_eq : (box27704_5_gram11_left.bind (run row27704Orientation.signs 32 0x82a5a28582b4a27452b342b3b26385b2b482b382a4728532a481a251854142b0b45021505320541042a7a287a2b582b5a1b552b3b263b053b482b132b03250324281b45185415421823052302130)) = box27704_5_gram12_run0 := by decide +kernel

private def box27704_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram12_run0.bind (run row27704Orientation.signs 7 0x82a5a28582b4a27452b342b3b263))).map Grid.toRows)
private def box27704_5_gram12_run32 : Option (Grid 12) := box27704_5_gram12_run32Rows.map Grid.ofRows
private theorem box27704_5_gram12_run32_eq : (box27704_5_gram12_run0.bind (run row27704Orientation.signs 7 0x82a5a28582b4a27452b342b3b263)) = box27704_5_gram12_run32 := by decide +kernel

private theorem box27704_5_gram12_run : box27704_5_gram11_left.bind (run row27704Orientation.signs 39 0x82a5a28582b4a27452b342b3b26385b2b482b382a4728532a481a251854142b0b45021505320541042a7a287a2b582b5a1b552b3b263b053b482b132b03250324281b45185415421823052302130) = box27704_5_gram12_run32 :=
  run_from_eq row27704Orientation.signs 32 7 0x82a5a28582b4a27452b342b3b26385b2b482b382a4728532a481a251854142b0b45021505320541042a7a287a2b582b5a1b552b3b263b053b482b132b03250324281b45185415421823052302130 box27704_5_gram12_run0_eq (box27704_5_gram12_run32_eq)

def box27704_5_gram12 : Tree 12 := .close 39 0x82a5a28582b4a27452b342b3b26385b2b482b382a4728532a481a251854142b0b45021505320541042a7a287a2b582b5a1b552b3b263b053b482b132b03250324281b45185415421823052302130
private theorem box27704_5_gram12_checked : box27704_5_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram12_run (by decide +kernel)

private def box27704_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram11_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130))).map Grid.toRows)
private def box27704_5_gram13_run0 : Option (Grid 12) := box27704_5_gram13_run0Rows.map Grid.ofRows
private theorem box27704_5_gram13_run0_eq : (box27704_5_gram11_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130)) = box27704_5_gram13_run0 := by decide +kernel

private theorem box27704_5_gram13_run : box27704_5_gram11_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130) = box27704_5_gram13_run0 :=
  box27704_5_gram13_run0_eq

def box27704_5_gram13 : Tree 12 := .close 5 0x42a7a281428182302130
private theorem box27704_5_gram13_checked : box27704_5_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram13_run (by decide +kernel)

def box27704_5_gram11 : Tree 12 := .split 6 0xb481a4814281408182308130 2 3 (35507073111334) box27704_5_gram12 box27704_5_gram13
private theorem box27704_5_gram11_checked : box27704_5_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram11_run box27704_5_gram11_left_eq box27704_5_gram11_right_eq box27704_5_gram12_checked box27704_5_gram13_checked

def box27704_5_gram9 : Tree 12 := .split 12 0xa251a1b55032ba81b05152b3b132b03252b6b26352302130 0 8 (91944236588365) box27704_5_gram10 box27704_5_gram11
private theorem box27704_5_gram9_checked : box27704_5_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram9_run box27704_5_gram9_left_eq box27704_5_gram9_right_eq box27704_5_gram10_checked box27704_5_gram11_checked

private def box27704_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram8_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_5_gram14_run0 : Option (Grid 12) := box27704_5_gram14_run0Rows.map Grid.ofRows
private theorem box27704_5_gram14_run0_eq : (box27704_5_gram8_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_5_gram14_run0 := by decide +kernel

private theorem box27704_5_gram14_run : box27704_5_gram8_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_5_gram14_run0 :=
  box27704_5_gram14_run0_eq

private def box27704_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram14_run0 0 0 0 8 (91944236588365) false).map Grid.toRows)
private def box27704_5_gram14_left : Option (Grid 12) := box27704_5_gram14_leftRows.map Grid.ofRows
private theorem box27704_5_gram14_left_eq : splitChild? row27704Orientation.signs box27704_5_gram14_run0 0 0 0 8 (91944236588365) false = box27704_5_gram14_left := by decide +kernel

private def box27704_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram14_run0 0 0 0 8 (91944236588365) true).map Grid.toRows)
private def box27704_5_gram14_right : Option (Grid 12) := box27704_5_gram14_rightRows.map Grid.ofRows
private theorem box27704_5_gram14_right_eq : splitChild? row27704Orientation.signs box27704_5_gram14_run0 0 0 0 8 (91944236588365) true = box27704_5_gram14_right := by decide +kernel

private def box27704_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram14_left.bind (run row27704Orientation.signs 16 0x42a7a481a2814281a4908490a1b5ba81a0814081b132b263b296928382308130))).map Grid.toRows)
private def box27704_5_gram15_run0 : Option (Grid 12) := box27704_5_gram15_run0Rows.map Grid.ofRows
private theorem box27704_5_gram15_run0_eq : (box27704_5_gram14_left.bind (run row27704Orientation.signs 16 0x42a7a481a2814281a4908490a1b5ba81a0814081b132b263b296928382308130)) = box27704_5_gram15_run0 := by decide +kernel

private theorem box27704_5_gram15_run : box27704_5_gram14_left.bind (run row27704Orientation.signs 16 0x42a7a481a2814281a4908490a1b5ba81a0814081b132b263b296928382308130) = box27704_5_gram15_run0 :=
  box27704_5_gram15_run0_eq

def box27704_5_gram15 : Tree 12 := .close 16 0x42a7a481a2814281a4908490a1b5ba81a0814081b132b263b296928382308130
private theorem box27704_5_gram15_checked : box27704_5_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram15_run (by decide +kernel)

private def box27704_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram14_right.bind (run row27704Orientation.signs 17 0x92809240824042a7a274a472a481a281a1b5ba814281b1329283b263b28182308130))).map Grid.toRows)
private def box27704_5_gram16_run0 : Option (Grid 12) := box27704_5_gram16_run0Rows.map Grid.ofRows
private theorem box27704_5_gram16_run0_eq : (box27704_5_gram14_right.bind (run row27704Orientation.signs 17 0x92809240824042a7a274a472a481a281a1b5ba814281b1329283b263b28182308130)) = box27704_5_gram16_run0 := by decide +kernel

private theorem box27704_5_gram16_run : box27704_5_gram14_right.bind (run row27704Orientation.signs 17 0x92809240824042a7a274a472a481a281a1b5ba814281b1329283b263b28182308130) = box27704_5_gram16_run0 :=
  box27704_5_gram16_run0_eq

def box27704_5_gram16 : Tree 12 := .close 17 0x92809240824042a7a274a472a481a281a1b5ba814281b1329283b263b28182308130
private theorem box27704_5_gram16_checked : box27704_5_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram16_run (by decide +kernel)

def box27704_5_gram14 : Tree 12 := .split 1 0x2130 0 8 (91944236588365) box27704_5_gram15 box27704_5_gram16
private theorem box27704_5_gram14_checked : box27704_5_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram14_run box27704_5_gram14_left_eq box27704_5_gram14_right_eq box27704_5_gram15_checked box27704_5_gram16_checked

def box27704_5_gram8 : Tree 12 := .split 2 0xa0839083 2 3 (52030591984982) box27704_5_gram9 box27704_5_gram14
private theorem box27704_5_gram8_checked : box27704_5_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram8_run box27704_5_gram8_left_eq box27704_5_gram8_right_eq box27704_5_gram9_checked box27704_5_gram14_checked

def box27704_5_gram2 : Tree 12 := .split 0 0x0 0 8 (69132184190016) box27704_5_gram3 box27704_5_gram8
private theorem box27704_5_gram2_checked : box27704_5_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram2_run box27704_5_gram2_left_eq box27704_5_gram2_right_eq box27704_5_gram3_checked box27704_5_gram8_checked

private def box27704_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram1_right.bind (run row27704Orientation.signs 19 0xb13242815261b263613221306120321060535021b26552635231213032108230213032102130))).map Grid.toRows)
private def box27704_5_gram17_run0 : Option (Grid 12) := box27704_5_gram17_run0Rows.map Grid.ofRows
private theorem box27704_5_gram17_run0_eq : (box27704_5_gram1_right.bind (run row27704Orientation.signs 19 0xb13242815261b263613221306120321060535021b26552635231213032108230213032102130)) = box27704_5_gram17_run0 := by decide +kernel

private theorem box27704_5_gram17_run : box27704_5_gram1_right.bind (run row27704Orientation.signs 19 0xb13242815261b263613221306120321060535021b26552635231213032108230213032102130) = box27704_5_gram17_run0 :=
  box27704_5_gram17_run0_eq

private def box27704_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram17_run0 0 0 0 8 (69132184190016) false).map Grid.toRows)
private def box27704_5_gram17_left : Option (Grid 12) := box27704_5_gram17_leftRows.map Grid.ofRows
private theorem box27704_5_gram17_left_eq : splitChild? row27704Orientation.signs box27704_5_gram17_run0 0 0 0 8 (69132184190016) false = box27704_5_gram17_left := by decide +kernel

private def box27704_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram17_run0 0 0 0 8 (69132184190016) true).map Grid.toRows)
private def box27704_5_gram17_right : Option (Grid 12) := box27704_5_gram17_rightRows.map Grid.ofRows
private theorem box27704_5_gram17_right_eq : splitChild? row27704Orientation.signs box27704_5_gram17_run0 0 0 0 8 (69132184190016) true = box27704_5_gram17_right := by decide +kernel

private def box27704_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram17_left.bind (run row27704Orientation.signs 15 0x4081542184904081a051a1b5ba814281a081954154215021849091808230))).map Grid.toRows)
private def box27704_5_gram18_run0 : Option (Grid 12) := box27704_5_gram18_run0Rows.map Grid.ofRows
private theorem box27704_5_gram18_run0_eq : (box27704_5_gram17_left.bind (run row27704Orientation.signs 15 0x4081542184904081a051a1b5ba814281a081954154215021849091808230)) = box27704_5_gram18_run0 := by decide +kernel

private theorem box27704_5_gram18_run : box27704_5_gram17_left.bind (run row27704Orientation.signs 15 0x4081542184904081a051a1b5ba814281a081954154215021849091808230) = box27704_5_gram18_run0 :=
  box27704_5_gram18_run0_eq

private def box27704_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram18_run0 0 0 0 8 (46320131791667) false).map Grid.toRows)
private def box27704_5_gram18_left : Option (Grid 12) := box27704_5_gram18_leftRows.map Grid.ofRows
private theorem box27704_5_gram18_left_eq : splitChild? row27704Orientation.signs box27704_5_gram18_run0 0 0 0 8 (46320131791667) false = box27704_5_gram18_left := by decide +kernel

private def box27704_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram18_run0 0 0 0 8 (46320131791667) true).map Grid.toRows)
private def box27704_5_gram18_right : Option (Grid 12) := box27704_5_gram18_rightRows.map Grid.ofRows
private theorem box27704_5_gram18_right_eq : splitChild? row27704Orientation.signs box27704_5_gram18_run0 0 0 0 8 (46320131791667) true = box27704_5_gram18_right := by decide +kernel

private def box27704_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram18_left.bind (run row27704Orientation.signs 32 0xa472a261a621a480a6b8a1b5a274a082ba21a4804280a095a165a2745043a681a081a0518490a480438042809540a1659083b182a6814281a081408186219521849091808230))).map Grid.toRows)
private def box27704_5_gram19_run0 : Option (Grid 12) := box27704_5_gram19_run0Rows.map Grid.ofRows
private theorem box27704_5_gram19_run0_eq : (box27704_5_gram18_left.bind (run row27704Orientation.signs 32 0xa472a261a621a480a6b8a1b5a274a082ba21a4804280a095a165a2745043a681a081a0518490a480438042809540a1659083b182a6814281a081408186219521849091808230)) = box27704_5_gram19_run0 := by decide +kernel

private def box27704_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram19_run0.bind (run row27704Orientation.signs 3 0xa472a261a621))).map Grid.toRows)
private def box27704_5_gram19_run32 : Option (Grid 12) := box27704_5_gram19_run32Rows.map Grid.ofRows
private theorem box27704_5_gram19_run32_eq : (box27704_5_gram19_run0.bind (run row27704Orientation.signs 3 0xa472a261a621)) = box27704_5_gram19_run32 := by decide +kernel

private theorem box27704_5_gram19_run : box27704_5_gram18_left.bind (run row27704Orientation.signs 35 0xa472a261a621a480a6b8a1b5a274a082ba21a4804280a095a165a2745043a681a081a0518490a480438042809540a1659083b182a6814281a081408186219521849091808230) = box27704_5_gram19_run32 :=
  run_from_eq row27704Orientation.signs 32 3 0xa472a261a621a480a6b8a1b5a274a082ba21a4804280a095a165a2745043a681a081a0518490a480438042809540a1659083b182a6814281a081408186219521849091808230 box27704_5_gram19_run0_eq (box27704_5_gram19_run32_eq)

def box27704_5_gram19 : Tree 12 := .close 35 0xa472a261a621a480a6b8a1b5a274a082ba21a4804280a095a165a2745043a681a081a0518490a480438042809540a1659083b182a6814281a081408186219521849091808230
private theorem box27704_5_gram19_checked : box27704_5_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram19_run (by decide +kernel)

private def box27704_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram18_right.bind (run row27704Orientation.signs 24 0xa274a4724281a480a280a095a274a08250419521a490849091809540a274928390834281a08140818490a48082308130))).map Grid.toRows)
private def box27704_5_gram20_run0 : Option (Grid 12) := box27704_5_gram20_run0Rows.map Grid.ofRows
private theorem box27704_5_gram20_run0_eq : (box27704_5_gram18_right.bind (run row27704Orientation.signs 24 0xa274a4724281a480a280a095a274a08250419521a490849091809540a274928390834281a08140818490a48082308130)) = box27704_5_gram20_run0 := by decide +kernel

private theorem box27704_5_gram20_run : box27704_5_gram18_right.bind (run row27704Orientation.signs 24 0xa274a4724281a480a280a095a274a08250419521a490849091809540a274928390834281a08140818490a48082308130) = box27704_5_gram20_run0 :=
  box27704_5_gram20_run0_eq

def box27704_5_gram20 : Tree 12 := .close 24 0xa274a4724281a480a280a095a274a08250419521a490849091809540a274928390834281a08140818490a48082308130
private theorem box27704_5_gram20_checked : box27704_5_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram20_run (by decide +kernel)

def box27704_5_gram18 : Tree 12 := .split 15 0x4081542184904081a051a1b5ba814281a081954154215021849091808230 0 8 (46320131791667) box27704_5_gram19 box27704_5_gram20
private theorem box27704_5_gram18_checked : box27704_5_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram18_run box27704_5_gram18_left_eq box27704_5_gram18_right_eq box27704_5_gram19_checked box27704_5_gram20_checked

private def box27704_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram17_right.bind (run row27704Orientation.signs 6 0xa1b59283a0839083ba818230))).map Grid.toRows)
private def box27704_5_gram21_run0 : Option (Grid 12) := box27704_5_gram21_run0Rows.map Grid.ofRows
private theorem box27704_5_gram21_run0_eq : (box27704_5_gram17_right.bind (run row27704Orientation.signs 6 0xa1b59283a0839083ba818230)) = box27704_5_gram21_run0 := by decide +kernel

private theorem box27704_5_gram21_run : box27704_5_gram17_right.bind (run row27704Orientation.signs 6 0xa1b59283a0839083ba818230) = box27704_5_gram21_run0 :=
  box27704_5_gram21_run0_eq

private def box27704_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram21_run0 0 0 0 8 (91944236588365) false).map Grid.toRows)
private def box27704_5_gram21_left : Option (Grid 12) := box27704_5_gram21_leftRows.map Grid.ofRows
private theorem box27704_5_gram21_left_eq : splitChild? row27704Orientation.signs box27704_5_gram21_run0 0 0 0 8 (91944236588365) false = box27704_5_gram21_left := by decide +kernel

private def box27704_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram21_run0 0 0 0 8 (91944236588365) true).map Grid.toRows)
private def box27704_5_gram21_right : Option (Grid 12) := box27704_5_gram21_rightRows.map Grid.ofRows
private theorem box27704_5_gram21_right_eq : splitChild? row27704Orientation.signs box27704_5_gram21_run0 0 0 0 8 (91944236588365) true = box27704_5_gram21_right := by decide +kernel

private def box27704_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram21_left.bind (run row27704Orientation.signs 19 0x52a8a297a27485415421a490974090837092a082708297424281408192318490918082308130))).map Grid.toRows)
private def box27704_5_gram22_run0 : Option (Grid 12) := box27704_5_gram22_run0Rows.map Grid.ofRows
private theorem box27704_5_gram22_run0_eq : (box27704_5_gram21_left.bind (run row27704Orientation.signs 19 0x52a8a297a27485415421a490974090837092a082708297424281408192318490918082308130)) = box27704_5_gram22_run0 := by decide +kernel

private theorem box27704_5_gram22_run : box27704_5_gram21_left.bind (run row27704Orientation.signs 19 0x52a8a297a27485415421a490974090837092a082708297424281408192318490918082308130) = box27704_5_gram22_run0 :=
  box27704_5_gram22_run0_eq

def box27704_5_gram22 : Tree 12 := .close 19 0x52a8a297a27485415421a490974090837092a082708297424281408192318490918082308130
private theorem box27704_5_gram22_checked : box27704_5_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram22_run (by decide +kernel)

private def box27704_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram21_right.bind (run row27704Orientation.signs 10 0x42a7a281a490a2909283a0839083a08282308130))).map Grid.toRows)
private def box27704_5_gram23_run0 : Option (Grid 12) := box27704_5_gram23_run0Rows.map Grid.ofRows
private theorem box27704_5_gram23_run0_eq : (box27704_5_gram21_right.bind (run row27704Orientation.signs 10 0x42a7a281a490a2909283a0839083a08282308130)) = box27704_5_gram23_run0 := by decide +kernel

private theorem box27704_5_gram23_run : box27704_5_gram21_right.bind (run row27704Orientation.signs 10 0x42a7a281a490a2909283a0839083a08282308130) = box27704_5_gram23_run0 :=
  box27704_5_gram23_run0_eq

def box27704_5_gram23 : Tree 12 := .close 10 0x42a7a281a490a2909283a0839083a08282308130
private theorem box27704_5_gram23_checked : box27704_5_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram23_run (by decide +kernel)

def box27704_5_gram21 : Tree 12 := .split 6 0xa1b59283a0839083ba818230 0 8 (91944236588365) box27704_5_gram22 box27704_5_gram23
private theorem box27704_5_gram21_checked : box27704_5_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram21_run box27704_5_gram21_left_eq box27704_5_gram21_right_eq box27704_5_gram22_checked box27704_5_gram23_checked

def box27704_5_gram17 : Tree 12 := .split 19 0xb13242815261b263613221306120321060535021b26552635231213032108230213032102130 0 8 (69132184190016) box27704_5_gram18 box27704_5_gram21
private theorem box27704_5_gram17_checked : box27704_5_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram17_run box27704_5_gram17_left_eq box27704_5_gram17_right_eq box27704_5_gram18_checked box27704_5_gram21_checked

def box27704_5_gram1 : Tree 12 := .split 0 0x0 2 3 (85077629732278) box27704_5_gram2 box27704_5_gram17
private theorem box27704_5_gram1_checked : box27704_5_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram1_run box27704_5_gram1_left_eq box27704_5_gram1_right_eq box27704_5_gram2_checked box27704_5_gram17_checked

private theorem box27704_5_gram24_run : box27704_5_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_5_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_5_gram0_right

private def box27704_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram0_right 0 0 2 3 (85077629732278) false).map Grid.toRows)
private def box27704_5_gram24_left : Option (Grid 12) := box27704_5_gram24_leftRows.map Grid.ofRows
private theorem box27704_5_gram24_left_eq : splitChild? row27704Orientation.signs box27704_5_gram0_right 0 0 2 3 (85077629732278) false = box27704_5_gram24_left := by decide +kernel

private def box27704_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram0_right 0 0 2 3 (85077629732278) true).map Grid.toRows)
private def box27704_5_gram24_right : Option (Grid 12) := box27704_5_gram24_rightRows.map Grid.ofRows
private theorem box27704_5_gram24_right_eq : splitChild? row27704Orientation.signs box27704_5_gram0_right 0 0 2 3 (85077629732278) true = box27704_5_gram24_right := by decide +kernel

private def box27704_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram24_left.bind (run row27704Orientation.signs 2 0x82b32130))).map Grid.toRows)
private def box27704_5_gram25_run0 : Option (Grid 12) := box27704_5_gram25_run0Rows.map Grid.ofRows
private theorem box27704_5_gram25_run0_eq : (box27704_5_gram24_left.bind (run row27704Orientation.signs 2 0x82b32130)) = box27704_5_gram25_run0 := by decide +kernel

private theorem box27704_5_gram25_run : box27704_5_gram24_left.bind (run row27704Orientation.signs 2 0x82b32130) = box27704_5_gram25_run0 :=
  box27704_5_gram25_run0_eq

private def box27704_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram25_run0 0 0 0 8 (160380393783412) false).map Grid.toRows)
private def box27704_5_gram25_left : Option (Grid 12) := box27704_5_gram25_leftRows.map Grid.ofRows
private theorem box27704_5_gram25_left_eq : splitChild? row27704Orientation.signs box27704_5_gram25_run0 0 0 0 8 (160380393783412) false = box27704_5_gram25_left := by decide +kernel

private def box27704_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram25_run0 0 0 0 8 (160380393783412) true).map Grid.toRows)
private def box27704_5_gram25_right : Option (Grid 12) := box27704_5_gram25_rightRows.map Grid.ofRows
private theorem box27704_5_gram25_right_eq : splitChild? row27704Orientation.signs box27704_5_gram25_run0 0 0 0 8 (160380393783412) true = box27704_5_gram25_right := by decide +kernel

private def box27704_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram25_left.bind (run row27704Orientation.signs 3 0xa08390834380))).map Grid.toRows)
private def box27704_5_gram26_run0 : Option (Grid 12) := box27704_5_gram26_run0Rows.map Grid.ofRows
private theorem box27704_5_gram26_run0_eq : (box27704_5_gram25_left.bind (run row27704Orientation.signs 3 0xa08390834380)) = box27704_5_gram26_run0 := by decide +kernel

private theorem box27704_5_gram26_run : box27704_5_gram25_left.bind (run row27704Orientation.signs 3 0xa08390834380) = box27704_5_gram26_run0 :=
  box27704_5_gram26_run0_eq

private def box27704_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram26_run0 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box27704_5_gram26_left : Option (Grid 12) := box27704_5_gram26_leftRows.map Grid.ofRows
private theorem box27704_5_gram26_left_eq : splitChild? row27704Orientation.signs box27704_5_gram26_run0 0 0 2 3 (52030591984982) false = box27704_5_gram26_left := by decide +kernel

private def box27704_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram26_run0 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box27704_5_gram26_right : Option (Grid 12) := box27704_5_gram26_rightRows.map Grid.ofRows
private theorem box27704_5_gram26_right_eq : splitChild? row27704Orientation.signs box27704_5_gram26_run0 0 0 2 3 (52030591984982) true = box27704_5_gram26_right := by decide +kernel

private def box27704_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram26_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b05152b3b13252b6b2632130))).map Grid.toRows)
private def box27704_5_gram27_run0 : Option (Grid 12) := box27704_5_gram27_run0Rows.map Grid.ofRows
private theorem box27704_5_gram27_run0_eq : (box27704_5_gram26_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b05152b3b13252b6b2632130)) = box27704_5_gram27_run0 := by decide +kernel

private theorem box27704_5_gram27_run : box27704_5_gram26_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b05152b3b13252b6b2632130) = box27704_5_gram27_run0 :=
  box27704_5_gram27_run0_eq

private def box27704_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram27_run0 0 0 0 8 (137568341385063) false).map Grid.toRows)
private def box27704_5_gram27_left : Option (Grid 12) := box27704_5_gram27_leftRows.map Grid.ofRows
private theorem box27704_5_gram27_left_eq : splitChild? row27704Orientation.signs box27704_5_gram27_run0 0 0 0 8 (137568341385063) false = box27704_5_gram27_left := by decide +kernel

private def box27704_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram27_run0 0 0 0 8 (137568341385063) true).map Grid.toRows)
private def box27704_5_gram27_right : Option (Grid 12) := box27704_5_gram27_rightRows.map Grid.ofRows
private theorem box27704_5_gram27_right_eq : splitChild? row27704Orientation.signs box27704_5_gram27_run0 0 0 0 8 (137568341385063) true = box27704_5_gram27_right := by decide +kernel

private def box27704_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram27_left.bind (run row27704Orientation.signs 6 0xb481408184909083a4818130))).map Grid.toRows)
private def box27704_5_gram28_run0 : Option (Grid 12) := box27704_5_gram28_run0Rows.map Grid.ofRows
private theorem box27704_5_gram28_run0_eq : (box27704_5_gram27_left.bind (run row27704Orientation.signs 6 0xb481408184909083a4818130)) = box27704_5_gram28_run0 := by decide +kernel

private theorem box27704_5_gram28_run : box27704_5_gram27_left.bind (run row27704Orientation.signs 6 0xb481408184909083a4818130) = box27704_5_gram28_run0 :=
  box27704_5_gram28_run0_eq

private def box27704_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram28_run0 0 0 2 3 (35507073111334) false).map Grid.toRows)
private def box27704_5_gram28_left : Option (Grid 12) := box27704_5_gram28_leftRows.map Grid.ofRows
private theorem box27704_5_gram28_left_eq : splitChild? row27704Orientation.signs box27704_5_gram28_run0 0 0 2 3 (35507073111334) false = box27704_5_gram28_left := by decide +kernel

private def box27704_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram28_run0 0 0 2 3 (35507073111334) true).map Grid.toRows)
private def box27704_5_gram28_right : Option (Grid 12) := box27704_5_gram28_rightRows.map Grid.ofRows
private theorem box27704_5_gram28_right_eq : splitChild? row27704Orientation.signs box27704_5_gram28_run0 0 0 2 3 (35507073111334) true = box27704_5_gram28_right := by decide +kernel

private def box27704_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram28_left.bind (run row27704Orientation.signs 32 0x527454b352b342b37563b26353b243b2b482b38273827642b3427342648142b0b4508240541042a782b46132b0325032a481a251b45021506120541042a7a2b5a1b552b3b263b0536053b4828632b132b03250324281b4515421823052302130))).map Grid.toRows)
private def box27704_5_gram29_run0 : Option (Grid 12) := box27704_5_gram29_run0Rows.map Grid.ofRows
private theorem box27704_5_gram29_run0_eq : (box27704_5_gram28_left.bind (run row27704Orientation.signs 32 0x527454b352b342b37563b26353b243b2b482b38273827642b3427342648142b0b4508240541042a782b46132b0325032a481a251b45021506120541042a7a2b5a1b552b3b263b0536053b4828632b132b03250324281b4515421823052302130)) = box27704_5_gram29_run0 := by decide +kernel

private def box27704_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram29_run0.bind (run row27704Orientation.signs 16 0x527454b352b342b37563b26353b243b2b482b38273827642b3427342648142b0))).map Grid.toRows)
private def box27704_5_gram29_run32 : Option (Grid 12) := box27704_5_gram29_run32Rows.map Grid.ofRows
private theorem box27704_5_gram29_run32_eq : (box27704_5_gram29_run0.bind (run row27704Orientation.signs 16 0x527454b352b342b37563b26353b243b2b482b38273827642b3427342648142b0)) = box27704_5_gram29_run32 := by decide +kernel

private theorem box27704_5_gram29_run : box27704_5_gram28_left.bind (run row27704Orientation.signs 48 0x527454b352b342b37563b26353b243b2b482b38273827642b3427342648142b0b4508240541042a782b46132b0325032a481a251b45021506120541042a7a2b5a1b552b3b263b0536053b4828632b132b03250324281b4515421823052302130) = box27704_5_gram29_run32 :=
  run_from_eq row27704Orientation.signs 32 16 0x527454b352b342b37563b26353b243b2b482b38273827642b3427342648142b0b4508240541042a782b46132b0325032a481a251b45021506120541042a7a2b5a1b552b3b263b0536053b4828632b132b03250324281b4515421823052302130 box27704_5_gram29_run0_eq (box27704_5_gram29_run32_eq)

def box27704_5_gram29 : Tree 12 := .close 48 0x527454b352b342b37563b26353b243b2b482b38273827642b3427342648142b0b4508240541042a782b46132b0325032a481a251b45021506120541042a7a2b5a1b552b3b263b0536053b4828632b132b03250324281b4515421823052302130
private theorem box27704_5_gram29_checked : box27704_5_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram29_run (by decide +kernel)

private def box27704_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram28_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130))).map Grid.toRows)
private def box27704_5_gram30_run0 : Option (Grid 12) := box27704_5_gram30_run0Rows.map Grid.ofRows
private theorem box27704_5_gram30_run0_eq : (box27704_5_gram28_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130)) = box27704_5_gram30_run0 := by decide +kernel

private theorem box27704_5_gram30_run : box27704_5_gram28_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130) = box27704_5_gram30_run0 :=
  box27704_5_gram30_run0_eq

def box27704_5_gram30 : Tree 12 := .close 5 0x42a7a281428182302130
private theorem box27704_5_gram30_checked : box27704_5_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram30_run (by decide +kernel)

def box27704_5_gram28 : Tree 12 := .split 6 0xb481408184909083a4818130 2 3 (35507073111334) box27704_5_gram29 box27704_5_gram30
private theorem box27704_5_gram28_checked : box27704_5_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram28_run box27704_5_gram28_left_eq box27704_5_gram28_right_eq box27704_5_gram29_checked box27704_5_gram30_checked

private def box27704_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram27_right.bind (run row27704Orientation.signs 32 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a09180914031a380914081934391403191404391a0914091914091309083a2814081423184904380918082308130))).map Grid.toRows)
private def box27704_5_gram31_run0 : Option (Grid 12) := box27704_5_gram31_run0Rows.map Grid.ofRows
private theorem box27704_5_gram31_run0_eq : (box27704_5_gram27_right.bind (run row27704Orientation.signs 32 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a09180914031a380914081934391403191404391a0914091914091309083a2814081423184904380918082308130)) = box27704_5_gram31_run0 := by decide +kernel

private def box27704_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram31_run0.bind (run row27704Orientation.signs 32 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a09180914081))).map Grid.toRows)
private def box27704_5_gram31_run32 : Option (Grid 12) := box27704_5_gram31_run32Rows.map Grid.ofRows
private theorem box27704_5_gram31_run32_eq : (box27704_5_gram31_run0.bind (run row27704Orientation.signs 32 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a09180914081)) = box27704_5_gram31_run32 := by decide +kernel

private def box27704_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram31_run32.bind (run row27704Orientation.signs 32 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5))).map Grid.toRows)
private def box27704_5_gram31_run64 : Option (Grid 12) := box27704_5_gram31_run64Rows.map Grid.ofRows
private theorem box27704_5_gram31_run64_eq : (box27704_5_gram31_run32.bind (run row27704Orientation.signs 32 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5)) = box27704_5_gram31_run64 := by decide +kernel

private def box27704_5_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram31_run64.bind (run row27704Orientation.signs 30 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a981))).map Grid.toRows)
private def box27704_5_gram31_run96 : Option (Grid 12) := box27704_5_gram31_run96Rows.map Grid.ofRows
private theorem box27704_5_gram31_run96_eq : (box27704_5_gram31_run64.bind (run row27704Orientation.signs 30 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a981)) = box27704_5_gram31_run96 := by decide +kernel

private theorem box27704_5_gram31_run : box27704_5_gram27_right.bind (run row27704Orientation.signs 126 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a09180914031a380914081934391403191404391a0914091914091309083a2814081423184904380918082308130) = box27704_5_gram31_run96 :=
  run_from_eq row27704Orientation.signs 32 94 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a09180914031a380914081934391403191404391a0914091914091309083a2814081423184904380918082308130 box27704_5_gram31_run0_eq (run_from_eq row27704Orientation.signs 32 62 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a09180914081 box27704_5_gram31_run32_eq (run_from_eq row27704Orientation.signs 32 30 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5 box27704_5_gram31_run64_eq (box27704_5_gram31_run96_eq)))

private def box27704_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram31_run96 0 0 2 3 (35507073111334) false).map Grid.toRows)
private def box27704_5_gram31_left : Option (Grid 12) := box27704_5_gram31_leftRows.map Grid.ofRows
private theorem box27704_5_gram31_left_eq : splitChild? row27704Orientation.signs box27704_5_gram31_run96 0 0 2 3 (35507073111334) false = box27704_5_gram31_left := by decide +kernel

private def box27704_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram31_run96 0 0 2 3 (35507073111334) true).map Grid.toRows)
private def box27704_5_gram31_right : Option (Grid 12) := box27704_5_gram31_rightRows.map Grid.ofRows
private theorem box27704_5_gram31_right_eq : splitChild? row27704Orientation.signs box27704_5_gram31_run96 0 0 2 3 (35507073111334) true = box27704_5_gram31_right := by decide +kernel

private def box27704_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram31_left.bind (run row27704Orientation.signs 14 0x42a742a5a27452b3b263b382a4725432a28142818240823052302130))).map Grid.toRows)
private def box27704_5_gram32_run0 : Option (Grid 12) := box27704_5_gram32_run0Rows.map Grid.ofRows
private theorem box27704_5_gram32_run0_eq : (box27704_5_gram31_left.bind (run row27704Orientation.signs 14 0x42a742a5a27452b3b263b382a4725432a28142818240823052302130)) = box27704_5_gram32_run0 := by decide +kernel

private theorem box27704_5_gram32_run : box27704_5_gram31_left.bind (run row27704Orientation.signs 14 0x42a742a5a27452b3b263b382a4725432a28142818240823052302130) = box27704_5_gram32_run0 :=
  box27704_5_gram32_run0_eq

def box27704_5_gram32 : Tree 12 := .close 14 0x42a742a5a27452b3b263b382a4725432a28142818240823052302130
private theorem box27704_5_gram32_checked : box27704_5_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram32_run (by decide +kernel)

private def box27704_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram31_right.bind (run row27704Orientation.signs 7 0x9821219092809240824092308230))).map Grid.toRows)
private def box27704_5_gram33_run0 : Option (Grid 12) := box27704_5_gram33_run0Rows.map Grid.ofRows
private theorem box27704_5_gram33_run0_eq : (box27704_5_gram31_right.bind (run row27704Orientation.signs 7 0x9821219092809240824092308230)) = box27704_5_gram33_run0 := by decide +kernel

private theorem box27704_5_gram33_run : box27704_5_gram31_right.bind (run row27704Orientation.signs 7 0x9821219092809240824092308230) = box27704_5_gram33_run0 :=
  box27704_5_gram33_run0_eq

def box27704_5_gram33 : Tree 12 := .close 7 0x9821219092809240824092308230
private theorem box27704_5_gram33_checked : box27704_5_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram33_run (by decide +kernel)

def box27704_5_gram31 : Tree 12 := .split 126 0x42a7a2b39083ba32a3918091a981a481a3809140a1b581939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a0918091a98140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a09180914031a380914081934391403191404391a0914091914091309083a2814081423184904380918082308130 2 3 (35507073111334) box27704_5_gram32 box27704_5_gram33
private theorem box27704_5_gram31_checked : box27704_5_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram31_run box27704_5_gram31_left_eq box27704_5_gram31_right_eq box27704_5_gram32_checked box27704_5_gram33_checked

def box27704_5_gram27 : Tree 12 := .split 8 0xa1b5ba81b05152b3b13252b6b2632130 0 8 (137568341385063) box27704_5_gram28 box27704_5_gram31
private theorem box27704_5_gram27_checked : box27704_5_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram27_run box27704_5_gram27_left_eq box27704_5_gram27_right_eq box27704_5_gram28_checked box27704_5_gram31_checked

private def box27704_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram26_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b281423182302130))).map Grid.toRows)
private def box27704_5_gram34_run0 : Option (Grid 12) := box27704_5_gram34_run0Rows.map Grid.ofRows
private theorem box27704_5_gram34_run0_eq : (box27704_5_gram26_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b281423182302130)) = box27704_5_gram34_run0 := by decide +kernel

private theorem box27704_5_gram34_run : box27704_5_gram26_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b281423182302130) = box27704_5_gram34_run0 :=
  box27704_5_gram34_run0_eq

private def box27704_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram34_run0 0 0 0 8 (137568341385063) false).map Grid.toRows)
private def box27704_5_gram34_left : Option (Grid 12) := box27704_5_gram34_leftRows.map Grid.ofRows
private theorem box27704_5_gram34_left_eq : splitChild? row27704Orientation.signs box27704_5_gram34_run0 0 0 0 8 (137568341385063) false = box27704_5_gram34_left := by decide +kernel

private def box27704_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram34_run0 0 0 0 8 (137568341385063) true).map Grid.toRows)
private def box27704_5_gram34_right : Option (Grid 12) := box27704_5_gram34_rightRows.map Grid.ofRows
private theorem box27704_5_gram34_right_eq : splitChild? row27704Orientation.signs box27704_5_gram34_run0 0 0 0 8 (137568341385063) true = box27704_5_gram34_right := by decide +kernel

private def box27704_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram34_left.bind (run row27704Orientation.signs 12 0x42a7a274a472a481428184909083a2814081a28082308130))).map Grid.toRows)
private def box27704_5_gram35_run0 : Option (Grid 12) := box27704_5_gram35_run0Rows.map Grid.ofRows
private theorem box27704_5_gram35_run0_eq : (box27704_5_gram34_left.bind (run row27704Orientation.signs 12 0x42a7a274a472a481428184909083a2814081a28082308130)) = box27704_5_gram35_run0 := by decide +kernel

private theorem box27704_5_gram35_run : box27704_5_gram34_left.bind (run row27704Orientation.signs 12 0x42a7a274a472a481428184909083a2814081a28082308130) = box27704_5_gram35_run0 :=
  box27704_5_gram35_run0_eq

def box27704_5_gram35 : Tree 12 := .close 12 0x42a7a274a472a481428184909083a2814081a28082308130
private theorem box27704_5_gram35_checked : box27704_5_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram35_run (by decide +kernel)

private def box27704_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram34_right.bind (run row27704Orientation.signs 8 0x42a7a472a281a490a082a28082308130))).map Grid.toRows)
private def box27704_5_gram36_run0 : Option (Grid 12) := box27704_5_gram36_run0Rows.map Grid.ofRows
private theorem box27704_5_gram36_run0_eq : (box27704_5_gram34_right.bind (run row27704Orientation.signs 8 0x42a7a472a281a490a082a28082308130)) = box27704_5_gram36_run0 := by decide +kernel

private theorem box27704_5_gram36_run : box27704_5_gram34_right.bind (run row27704Orientation.signs 8 0x42a7a472a281a490a082a28082308130) = box27704_5_gram36_run0 :=
  box27704_5_gram36_run0_eq

def box27704_5_gram36 : Tree 12 := .close 8 0x42a7a472a281a490a082a28082308130
private theorem box27704_5_gram36_checked : box27704_5_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram36_run (by decide +kernel)

def box27704_5_gram34 : Tree 12 := .split 8 0xa1b5ba81b132b263b281423182302130 0 8 (137568341385063) box27704_5_gram35 box27704_5_gram36
private theorem box27704_5_gram34_checked : box27704_5_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram34_run box27704_5_gram34_left_eq box27704_5_gram34_right_eq box27704_5_gram35_checked box27704_5_gram36_checked

def box27704_5_gram26 : Tree 12 := .split 3 0xa08390834380 2 3 (52030591984982) box27704_5_gram27 box27704_5_gram34
private theorem box27704_5_gram26_checked : box27704_5_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram26_run box27704_5_gram26_left_eq box27704_5_gram26_right_eq box27704_5_gram27_checked box27704_5_gram34_checked

private def box27704_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram25_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230))).map Grid.toRows)
private def box27704_5_gram37_run0 : Option (Grid 12) := box27704_5_gram37_run0Rows.map Grid.ofRows
private theorem box27704_5_gram37_run0_eq : (box27704_5_gram25_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230)) = box27704_5_gram37_run0 := by decide +kernel

private theorem box27704_5_gram37_run : box27704_5_gram25_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230) = box27704_5_gram37_run0 :=
  box27704_5_gram37_run0_eq

private def box27704_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram37_run0 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box27704_5_gram37_left : Option (Grid 12) := box27704_5_gram37_leftRows.map Grid.ofRows
private theorem box27704_5_gram37_left_eq : splitChild? row27704Orientation.signs box27704_5_gram37_run0 0 0 2 3 (52030591984982) false = box27704_5_gram37_left := by decide +kernel

private def box27704_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram37_run0 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box27704_5_gram37_right : Option (Grid 12) := box27704_5_gram37_rightRows.map Grid.ofRows
private theorem box27704_5_gram37_right_eq : splitChild? row27704Orientation.signs box27704_5_gram37_run0 0 0 2 3 (52030591984982) true = box27704_5_gram37_right := by decide +kernel

private theorem box27704_5_gram38_run : box27704_5_gram37_left.bind (run row27704Orientation.signs 0 0x0) = box27704_5_gram37_left :=
  run_from_zero row27704Orientation.signs 0 box27704_5_gram37_left

private def box27704_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram37_left 0 0 0 8 (183192446181761) false).map Grid.toRows)
private def box27704_5_gram38_left : Option (Grid 12) := box27704_5_gram38_leftRows.map Grid.ofRows
private theorem box27704_5_gram38_left_eq : splitChild? row27704Orientation.signs box27704_5_gram37_left 0 0 0 8 (183192446181761) false = box27704_5_gram38_left := by decide +kernel

private def box27704_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_5_gram37_left 0 0 0 8 (183192446181761) true).map Grid.toRows)
private def box27704_5_gram38_right : Option (Grid 12) := box27704_5_gram38_rightRows.map Grid.ofRows
private theorem box27704_5_gram38_right_eq : splitChild? row27704Orientation.signs box27704_5_gram37_left 0 0 0 8 (183192446181761) true = box27704_5_gram38_right := by decide +kernel

private def box27704_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram38_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_5_gram39_run0 : Option (Grid 12) := box27704_5_gram39_run0Rows.map Grid.ofRows
private theorem box27704_5_gram39_run0_eq : (box27704_5_gram38_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_5_gram39_run0 := by decide +kernel

private theorem box27704_5_gram39_run : box27704_5_gram38_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_5_gram39_run0 :=
  box27704_5_gram39_run0_eq

def box27704_5_gram39 : Tree 12 := .close 3 0x109391808130
private theorem box27704_5_gram39_checked : box27704_5_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box27704_5_gram39_run (by decide +kernel)

private def box27704_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram38_right.bind (run row27704Orientation.signs 3 0x983181909180))).map Grid.toRows)
private def box27704_5_gram40_run0 : Option (Grid 12) := box27704_5_gram40_run0Rows.map Grid.ofRows
private theorem box27704_5_gram40_run0_eq : (box27704_5_gram38_right.bind (run row27704Orientation.signs 3 0x983181909180)) = box27704_5_gram40_run0 := by decide +kernel

private theorem box27704_5_gram40_run : box27704_5_gram38_right.bind (run row27704Orientation.signs 3 0x983181909180) = box27704_5_gram40_run0 :=
  box27704_5_gram40_run0_eq

def box27704_5_gram40 : Tree 12 := .close 3 0x983181909180
private theorem box27704_5_gram40_checked : box27704_5_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram40_run (by decide +kernel)

def box27704_5_gram38 : Tree 12 := .split 0 0x0 0 8 (183192446181761) box27704_5_gram39 box27704_5_gram40
private theorem box27704_5_gram38_checked : box27704_5_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram38_run box27704_5_gram38_left_eq box27704_5_gram38_right_eq box27704_5_gram39_checked box27704_5_gram40_checked

private def box27704_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram37_right.bind (run row27704Orientation.signs 14 0xb082b03232b0b230823032b882b3b283b083b3828032b02182302130))).map Grid.toRows)
private def box27704_5_gram41_run0 : Option (Grid 12) := box27704_5_gram41_run0Rows.map Grid.ofRows
private theorem box27704_5_gram41_run0_eq : (box27704_5_gram37_right.bind (run row27704Orientation.signs 14 0xb082b03232b0b230823032b882b3b283b083b3828032b02182302130)) = box27704_5_gram41_run0 := by decide +kernel

private theorem box27704_5_gram41_run : box27704_5_gram37_right.bind (run row27704Orientation.signs 14 0xb082b03232b0b230823032b882b3b283b083b3828032b02182302130) = box27704_5_gram41_run0 :=
  box27704_5_gram41_run0_eq

def box27704_5_gram41 : Tree 12 := .close 14 0xb082b03232b0b230823032b882b3b283b083b3828032b02182302130
private theorem box27704_5_gram41_checked : box27704_5_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram41_run (by decide +kernel)

def box27704_5_gram37 : Tree 12 := .split 6 0xb132b2639140b28390838230 2 3 (52030591984982) box27704_5_gram38 box27704_5_gram41
private theorem box27704_5_gram37_checked : box27704_5_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram37_run box27704_5_gram37_left_eq box27704_5_gram37_right_eq box27704_5_gram38_checked box27704_5_gram41_checked

def box27704_5_gram25 : Tree 12 := .split 2 0x82b32130 0 8 (160380393783412) box27704_5_gram26 box27704_5_gram37
private theorem box27704_5_gram25_checked : box27704_5_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27704_5_gram25_run box27704_5_gram25_left_eq box27704_5_gram25_right_eq box27704_5_gram26_checked box27704_5_gram37_checked

private def box27704_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram24_right.bind (run row27704Orientation.signs 32 0x82a1a2818241842142a7a1b5a274a472b1328132a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210b398a298b98282302130))).map Grid.toRows)
private def box27704_5_gram42_run0 : Option (Grid 12) := box27704_5_gram42_run0Rows.map Grid.ofRows
private theorem box27704_5_gram42_run0_eq : (box27704_5_gram24_right.bind (run row27704Orientation.signs 32 0x82a1a2818241842142a7a1b5a274a472b1328132a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210b398a298b98282302130)) = box27704_5_gram42_run0 := by decide +kernel

private def box27704_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_5_gram42_run0.bind (run row27704Orientation.signs 12 0x82a1a2818241842142a7a1b5a274a472b1328132a291ba81))).map Grid.toRows)
private def box27704_5_gram42_run32 : Option (Grid 12) := box27704_5_gram42_run32Rows.map Grid.ofRows
private theorem box27704_5_gram42_run32_eq : (box27704_5_gram42_run0.bind (run row27704Orientation.signs 12 0x82a1a2818241842142a7a1b5a274a472b1328132a291ba81)) = box27704_5_gram42_run32 := by decide +kernel

private theorem box27704_5_gram42_run : box27704_5_gram24_right.bind (run row27704Orientation.signs 44 0x82a1a2818241842142a7a1b5a274a472b1328132a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210b398a298b98282302130) = box27704_5_gram42_run32 :=
  run_from_eq row27704Orientation.signs 32 12 0x82a1a2818241842142a7a1b5a274a472b1328132a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210b398a298b98282302130 box27704_5_gram42_run0_eq (box27704_5_gram42_run32_eq)

def box27704_5_gram42 : Tree 12 := .close 44 0x82a1a2818241842142a7a1b5a274a472b1328132a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210b398a298b98282302130
private theorem box27704_5_gram42_checked : box27704_5_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27704_5_gram42_run (by decide +kernel)

def box27704_5_gram24 : Tree 12 := .split 0 0x0 2 3 (85077629732278) box27704_5_gram25 box27704_5_gram42
private theorem box27704_5_gram24_checked : box27704_5_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_5_gram24_run box27704_5_gram24_left_eq box27704_5_gram24_right_eq box27704_5_gram25_checked box27704_5_gram42_checked

def box27704_5_gram0 : Tree 12 := .split 8 0x32102130321021303210a6b565b3b963 0 8 (114756288986714) box27704_5_gram1 box27704_5_gram24
private theorem box27704_5_gram0_checked : box27704_5_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_5_start = true :=
  Tree.checkToFrom_split_eq box27704_5_gram0_run box27704_5_gram0_left_eq box27704_5_gram0_right_eq box27704_5_gram1_checked box27704_5_gram24_checked

def box27704_5 : CoherenceTree 12 := .box box27704_5_gram0

theorem box27704_5_checked : box27704_5.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27704_5_gram0)
    box27704_5_start_eq box27704_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
