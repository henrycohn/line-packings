module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27704_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27704_4_start : Option (Grid 12) := box27704_4_startRows.map Grid.ofRows
private theorem box27704_4_start_eq : (some (angleStart row27704Pattern row27704Cuts (205265626766245, 205635062673177))) = box27704_4_start := by decide +kernel

private def box27704_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_start.bind (run row27704Orientation.signs 7 0x3210213032102130a6b5918465b3))).map Grid.toRows)
private def box27704_4_gram0_run0 : Option (Grid 12) := box27704_4_gram0_run0Rows.map Grid.ofRows
private theorem box27704_4_gram0_run0_eq : (box27704_4_start.bind (run row27704Orientation.signs 7 0x3210213032102130a6b5918465b3)) = box27704_4_gram0_run0 := by decide +kernel

private theorem box27704_4_gram0_run : box27704_4_start.bind (run row27704Orientation.signs 7 0x3210213032102130a6b5918465b3) = box27704_4_gram0_run0 :=
  box27704_4_gram0_run0_eq

private def box27704_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram0_run0 0 0 0 8 (114066519206825) false).map Grid.toRows)
private def box27704_4_gram0_left : Option (Grid 12) := box27704_4_gram0_leftRows.map Grid.ofRows
private theorem box27704_4_gram0_left_eq : splitChild? row27704Orientation.signs box27704_4_gram0_run0 0 0 0 8 (114066519206825) false = box27704_4_gram0_left := by decide +kernel

private def box27704_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram0_run0 0 0 0 8 (114066519206825) true).map Grid.toRows)
private def box27704_4_gram0_right : Option (Grid 12) := box27704_4_gram0_rightRows.map Grid.ofRows
private theorem box27704_4_gram0_right_eq : splitChild? row27704Orientation.signs box27704_4_gram0_run0 0 0 0 8 (114066519206825) true = box27704_4_gram0_right := by decide +kernel

private theorem box27704_4_gram1_run : box27704_4_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_4_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_4_gram0_left

private def box27704_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram0_left 0 0 2 3 (84267444142883) false).map Grid.toRows)
private def box27704_4_gram1_left : Option (Grid 12) := box27704_4_gram1_leftRows.map Grid.ofRows
private theorem box27704_4_gram1_left_eq : splitChild? row27704Orientation.signs box27704_4_gram0_left 0 0 2 3 (84267444142883) false = box27704_4_gram1_left := by decide +kernel

private def box27704_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram0_left 0 0 2 3 (84267444142883) true).map Grid.toRows)
private def box27704_4_gram1_right : Option (Grid 12) := box27704_4_gram1_rightRows.map Grid.ofRows
private theorem box27704_4_gram1_right_eq : splitChild? row27704Orientation.signs box27704_4_gram0_left 0 0 2 3 (84267444142883) true = box27704_4_gram1_right := by decide +kernel

private theorem box27704_4_gram2_run : box27704_4_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_4_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_4_gram1_left

private def box27704_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram1_left 0 0 0 8 (68282247473649) false).map Grid.toRows)
private def box27704_4_gram2_left : Option (Grid 12) := box27704_4_gram2_leftRows.map Grid.ofRows
private theorem box27704_4_gram2_left_eq : splitChild? row27704Orientation.signs box27704_4_gram1_left 0 0 0 8 (68282247473649) false = box27704_4_gram2_left := by decide +kernel

private def box27704_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram1_left 0 0 0 8 (68282247473649) true).map Grid.toRows)
private def box27704_4_gram2_right : Option (Grid 12) := box27704_4_gram2_rightRows.map Grid.ofRows
private theorem box27704_4_gram2_right_eq : splitChild? row27704Orientation.signs box27704_4_gram1_left 0 0 0 8 (68282247473649) true = box27704_4_gram2_right := by decide +kernel

private def box27704_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram2_left.bind (run row27704Orientation.signs 7 0x431040818490b083408184909180))).map Grid.toRows)
private def box27704_4_gram3_run0 : Option (Grid 12) := box27704_4_gram3_run0Rows.map Grid.ofRows
private theorem box27704_4_gram3_run0_eq : (box27704_4_gram2_left.bind (run row27704Orientation.signs 7 0x431040818490b083408184909180)) = box27704_4_gram3_run0 := by decide +kernel

private theorem box27704_4_gram3_run : box27704_4_gram2_left.bind (run row27704Orientation.signs 7 0x431040818490b083408184909180) = box27704_4_gram3_run0 :=
  box27704_4_gram3_run0_eq

private def box27704_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram3_run0 0 0 2 3 (51086192035396) false).map Grid.toRows)
private def box27704_4_gram3_left : Option (Grid 12) := box27704_4_gram3_leftRows.map Grid.ofRows
private theorem box27704_4_gram3_left_eq : splitChild? row27704Orientation.signs box27704_4_gram3_run0 0 0 2 3 (51086192035396) false = box27704_4_gram3_left := by decide +kernel

private def box27704_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram3_run0 0 0 2 3 (51086192035396) true).map Grid.toRows)
private def box27704_4_gram3_right : Option (Grid 12) := box27704_4_gram3_rightRows.map Grid.ofRows
private theorem box27704_4_gram3_right_eq : splitChild? row27704Orientation.signs box27704_4_gram3_run0 0 0 2 3 (51086192035396) true = box27704_4_gram3_right := by decide +kernel

private def box27704_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram3_left.bind (run row27704Orientation.signs 25 0xb042b43242b0b450541042a7b0845032b481a481b451a2515410a1b552b3ba32b132b032502152a7a28752b6b26382302130))).map Grid.toRows)
private def box27704_4_gram4_run0 : Option (Grid 12) := box27704_4_gram4_run0Rows.map Grid.ofRows
private theorem box27704_4_gram4_run0_eq : (box27704_4_gram3_left.bind (run row27704Orientation.signs 25 0xb042b43242b0b450541042a7b0845032b481a481b451a2515410a1b552b3ba32b132b032502152a7a28752b6b26382302130)) = box27704_4_gram4_run0 := by decide +kernel

private theorem box27704_4_gram4_run : box27704_4_gram3_left.bind (run row27704Orientation.signs 25 0xb042b43242b0b450541042a7b0845032b481a481b451a2515410a1b552b3ba32b132b032502152a7a28752b6b26382302130) = box27704_4_gram4_run0 :=
  box27704_4_gram4_run0_eq

def box27704_4_gram4 : Tree 12 := .close 25 0xb042b43242b0b450541042a7b0845032b481a481b451a2515410a1b552b3ba32b132b032502152a7a28752b6b26382302130
private theorem box27704_4_gram4_checked : box27704_4_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram4_run (by decide +kernel)

private def box27704_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram3_right.bind (run row27704Orientation.signs 21 0xa095a081a251a05195405410a1b56132ba819541952154215021526361b2b13252b6b263428082302130))).map Grid.toRows)
private def box27704_4_gram5_run0 : Option (Grid 12) := box27704_4_gram5_run0Rows.map Grid.ofRows
private theorem box27704_4_gram5_run0_eq : (box27704_4_gram3_right.bind (run row27704Orientation.signs 21 0xa095a081a251a05195405410a1b56132ba819541952154215021526361b2b13252b6b263428082302130)) = box27704_4_gram5_run0 := by decide +kernel

private theorem box27704_4_gram5_run : box27704_4_gram3_right.bind (run row27704Orientation.signs 21 0xa095a081a251a05195405410a1b56132ba819541952154215021526361b2b13252b6b263428082302130) = box27704_4_gram5_run0 :=
  box27704_4_gram5_run0_eq

private def box27704_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram5_run0 0 0 0 8 (45390111607061) false).map Grid.toRows)
private def box27704_4_gram5_left : Option (Grid 12) := box27704_4_gram5_leftRows.map Grid.ofRows
private theorem box27704_4_gram5_left_eq : splitChild? row27704Orientation.signs box27704_4_gram5_run0 0 0 0 8 (45390111607061) false = box27704_4_gram5_left := by decide +kernel

private def box27704_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram5_run0 0 0 0 8 (45390111607061) true).map Grid.toRows)
private def box27704_4_gram5_right : Option (Grid 12) := box27704_4_gram5_rightRows.map Grid.ofRows
private theorem box27704_4_gram5_right_eq : splitChild? row27704Orientation.signs box27704_4_gram5_run0 0 0 0 8 (45390111607061) true = box27704_4_gram5_right := by decide +kernel

private def box27704_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram5_left.bind (run row27704Orientation.signs 32 0x842042a782b4b453a4804380435054b8a2b842a78296b482b48142819231ba2186218490a4809180a28782969083a0814081b451854192318621849091808230))).map Grid.toRows)
private def box27704_4_gram6_run0 : Option (Grid 12) := box27704_4_gram6_run0Rows.map Grid.ofRows
private theorem box27704_4_gram6_run0_eq : (box27704_4_gram5_left.bind (run row27704Orientation.signs 32 0x842042a782b4b453a4804380435054b8a2b842a78296b482b48142819231ba2186218490a4809180a28782969083a0814081b451854192318621849091808230)) = box27704_4_gram6_run0 := by decide +kernel

private theorem box27704_4_gram6_run : box27704_4_gram5_left.bind (run row27704Orientation.signs 32 0x842042a782b4b453a4804380435054b8a2b842a78296b482b48142819231ba2186218490a4809180a28782969083a0814081b451854192318621849091808230) = box27704_4_gram6_run0 :=
  box27704_4_gram6_run0_eq

def box27704_4_gram6 : Tree 12 := .close 32 0x842042a782b4b453a4804380435054b8a2b842a78296b482b48142819231ba2186218490a4809180a28782969083a0814081b451854192318621849091808230
private theorem box27704_4_gram6_checked : box27704_4_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram6_run (by decide +kernel)

private def box27704_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram5_right.bind (run row27704Orientation.signs 21 0x52a882a5a274a472428185418490a480541052a742a7a2749083a2814281a08140818490a48082308130))).map Grid.toRows)
private def box27704_4_gram7_run0 : Option (Grid 12) := box27704_4_gram7_run0Rows.map Grid.ofRows
private theorem box27704_4_gram7_run0_eq : (box27704_4_gram5_right.bind (run row27704Orientation.signs 21 0x52a882a5a274a472428185418490a480541052a742a7a2749083a2814281a08140818490a48082308130)) = box27704_4_gram7_run0 := by decide +kernel

private theorem box27704_4_gram7_run : box27704_4_gram5_right.bind (run row27704Orientation.signs 21 0x52a882a5a274a472428185418490a480541052a742a7a2749083a2814281a08140818490a48082308130) = box27704_4_gram7_run0 :=
  box27704_4_gram7_run0_eq

def box27704_4_gram7 : Tree 12 := .close 21 0x52a882a5a274a472428185418490a480541052a742a7a2749083a2814281a08140818490a48082308130
private theorem box27704_4_gram7_checked : box27704_4_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram7_run (by decide +kernel)

def box27704_4_gram5 : Tree 12 := .split 21 0xa095a081a251a05195405410a1b56132ba819541952154215021526361b2b13252b6b263428082302130 0 8 (45390111607061) box27704_4_gram6 box27704_4_gram7
private theorem box27704_4_gram5_checked : box27704_4_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram5_run box27704_4_gram5_left_eq box27704_4_gram5_right_eq box27704_4_gram6_checked box27704_4_gram7_checked

def box27704_4_gram3 : Tree 12 := .split 7 0x431040818490b083408184909180 2 3 (51086192035396) box27704_4_gram4 box27704_4_gram5
private theorem box27704_4_gram3_checked : box27704_4_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram3_run box27704_4_gram3_left_eq box27704_4_gram3_right_eq box27704_4_gram4_checked box27704_4_gram5_checked

private def box27704_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram2_right.bind (run row27704Orientation.signs 1 0x9083))).map Grid.toRows)
private def box27704_4_gram8_run0 : Option (Grid 12) := box27704_4_gram8_run0Rows.map Grid.ofRows
private theorem box27704_4_gram8_run0_eq : (box27704_4_gram2_right.bind (run row27704Orientation.signs 1 0x9083)) = box27704_4_gram8_run0 := by decide +kernel

private theorem box27704_4_gram8_run : box27704_4_gram2_right.bind (run row27704Orientation.signs 1 0x9083) = box27704_4_gram8_run0 :=
  box27704_4_gram8_run0_eq

private def box27704_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram8_run0 0 0 2 3 (51086192035396) false).map Grid.toRows)
private def box27704_4_gram8_left : Option (Grid 12) := box27704_4_gram8_leftRows.map Grid.ofRows
private theorem box27704_4_gram8_left_eq : splitChild? row27704Orientation.signs box27704_4_gram8_run0 0 0 2 3 (51086192035396) false = box27704_4_gram8_left := by decide +kernel

private def box27704_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram8_run0 0 0 2 3 (51086192035396) true).map Grid.toRows)
private def box27704_4_gram8_right : Option (Grid 12) := box27704_4_gram8_rightRows.map Grid.ofRows
private theorem box27704_4_gram8_right_eq : splitChild? row27704Orientation.signs box27704_4_gram8_run0 0 0 2 3 (51086192035396) true = box27704_4_gram8_right := by decide +kernel

private def box27704_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram8_left.bind (run row27704Orientation.signs 14 0xa251a0515410a1b55032ba81b05152b3b132b03252b6b26352302130))).map Grid.toRows)
private def box27704_4_gram9_run0 : Option (Grid 12) := box27704_4_gram9_run0Rows.map Grid.ofRows
private theorem box27704_4_gram9_run0_eq : (box27704_4_gram8_left.bind (run row27704Orientation.signs 14 0xa251a0515410a1b55032ba81b05152b3b132b03252b6b26352302130)) = box27704_4_gram9_run0 := by decide +kernel

private theorem box27704_4_gram9_run : box27704_4_gram8_left.bind (run row27704Orientation.signs 14 0xa251a0515410a1b55032ba81b05152b3b132b03252b6b26352302130) = box27704_4_gram9_run0 :=
  box27704_4_gram9_run0_eq

private def box27704_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram9_run0 0 0 0 8 (91174383340237) false).map Grid.toRows)
private def box27704_4_gram9_left : Option (Grid 12) := box27704_4_gram9_leftRows.map Grid.ofRows
private theorem box27704_4_gram9_left_eq : splitChild? row27704Orientation.signs box27704_4_gram9_run0 0 0 0 8 (91174383340237) false = box27704_4_gram9_left := by decide +kernel

private def box27704_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram9_run0 0 0 0 8 (91174383340237) true).map Grid.toRows)
private def box27704_4_gram9_right : Option (Grid 12) := box27704_4_gram9_rightRows.map Grid.ofRows
private theorem box27704_4_gram9_right_eq : splitChild? row27704Orientation.signs box27704_4_gram9_run0 0 0 0 8 (91174383340237) true = box27704_4_gram9_right := by decide +kernel

private def box27704_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram9_left.bind (run row27704Orientation.signs 32 0xa274a25452b3b263b382a472a4814281534154b084902180b45052304310a2b842a7a1b5ba8582b4b084a274b482b1325032a48152814081a2518541534154b042b0a490849043802180b4508250431042a7b084b482b481a481a0814081b451825185418490541042a7a0959083a4814081954195218490918082308130))).map Grid.toRows)
private def box27704_4_gram10_run0 : Option (Grid 12) := box27704_4_gram10_run0Rows.map Grid.ofRows
private theorem box27704_4_gram10_run0_eq : (box27704_4_gram9_left.bind (run row27704Orientation.signs 32 0xa274a25452b3b263b382a472a4814281534154b084902180b45052304310a2b842a7a1b5ba8582b4b084a274b482b1325032a48152814081a2518541534154b042b0a490849043802180b4508250431042a7b084b482b481a481a0814081b451825185418490541042a7a0959083a4814081954195218490918082308130)) = box27704_4_gram10_run0 := by decide +kernel

private def box27704_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram10_run0.bind (run row27704Orientation.signs 31 0xa274a25452b3b263b382a472a4814281534154b084902180b45052304310a2b842a7a1b5ba8582b4b084a274b482b1325032a48152814081a25185415341))).map Grid.toRows)
private def box27704_4_gram10_run32 : Option (Grid 12) := box27704_4_gram10_run32Rows.map Grid.ofRows
private theorem box27704_4_gram10_run32_eq : (box27704_4_gram10_run0.bind (run row27704Orientation.signs 31 0xa274a25452b3b263b382a472a4814281534154b084902180b45052304310a2b842a7a1b5ba8582b4b084a274b482b1325032a48152814081a25185415341)) = box27704_4_gram10_run32 := by decide +kernel

private theorem box27704_4_gram10_run : box27704_4_gram9_left.bind (run row27704Orientation.signs 63 0xa274a25452b3b263b382a472a4814281534154b084902180b45052304310a2b842a7a1b5ba8582b4b084a274b482b1325032a48152814081a2518541534154b042b0a490849043802180b4508250431042a7b084b482b481a481a0814081b451825185418490541042a7a0959083a4814081954195218490918082308130) = box27704_4_gram10_run32 :=
  run_from_eq row27704Orientation.signs 32 31 0xa274a25452b3b263b382a472a4814281534154b084902180b45052304310a2b842a7a1b5ba8582b4b084a274b482b1325032a48152814081a2518541534154b042b0a490849043802180b4508250431042a7b084b482b481a481a0814081b451825185418490541042a7a0959083a4814081954195218490918082308130 box27704_4_gram10_run0_eq (box27704_4_gram10_run32_eq)

def box27704_4_gram10 : Tree 12 := .close 63 0xa274a25452b3b263b382a472a4814281534154b084902180b45052304310a2b842a7a1b5ba8582b4b084a274b482b1325032a48152814081a2518541534154b042b0a490849043802180b4508250431042a7b084b482b481a481a0814081b451825185418490541042a7a0959083a4814081954195218490918082308130
private theorem box27704_4_gram10_checked : box27704_4_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram10_run (by decide +kernel)

private def box27704_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram9_right.bind (run row27704Orientation.signs 12 0x849042a7b481a48142814081849040818490908382308130))).map Grid.toRows)
private def box27704_4_gram11_run0 : Option (Grid 12) := box27704_4_gram11_run0Rows.map Grid.ofRows
private theorem box27704_4_gram11_run0_eq : (box27704_4_gram9_right.bind (run row27704Orientation.signs 12 0x849042a7b481a48142814081849040818490908382308130)) = box27704_4_gram11_run0 := by decide +kernel

private theorem box27704_4_gram11_run : box27704_4_gram9_right.bind (run row27704Orientation.signs 12 0x849042a7b481a48142814081849040818490908382308130) = box27704_4_gram11_run0 :=
  box27704_4_gram11_run0_eq

private def box27704_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram11_run0 0 0 2 3 (34495565981653) false).map Grid.toRows)
private def box27704_4_gram11_left : Option (Grid 12) := box27704_4_gram11_leftRows.map Grid.ofRows
private theorem box27704_4_gram11_left_eq : splitChild? row27704Orientation.signs box27704_4_gram11_run0 0 0 2 3 (34495565981653) false = box27704_4_gram11_left := by decide +kernel

private def box27704_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram11_run0 0 0 2 3 (34495565981653) true).map Grid.toRows)
private def box27704_4_gram11_right : Option (Grid 12) := box27704_4_gram11_rightRows.map Grid.ofRows
private theorem box27704_4_gram11_right_eq : splitChild? row27704Orientation.signs box27704_4_gram11_run0 0 0 2 3 (34495565981653) true = box27704_4_gram11_right := by decide +kernel

private def box27704_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram11_left.bind (run row27704Orientation.signs 32 0x527454b352b342b37563b482b382738276427342435154b042b0b4505320541042a7a2b582b552b3b263b053b482b0325032b451854154214380823052302130))).map Grid.toRows)
private def box27704_4_gram12_run0 : Option (Grid 12) := box27704_4_gram12_run0Rows.map Grid.ofRows
private theorem box27704_4_gram12_run0_eq : (box27704_4_gram11_left.bind (run row27704Orientation.signs 32 0x527454b352b342b37563b482b382738276427342435154b042b0b4505320541042a7a2b582b552b3b263b053b482b0325032b451854154214380823052302130)) = box27704_4_gram12_run0 := by decide +kernel

private theorem box27704_4_gram12_run : box27704_4_gram11_left.bind (run row27704Orientation.signs 32 0x527454b352b342b37563b482b382738276427342435154b042b0b4505320541042a7a2b582b552b3b263b053b482b0325032b451854154214380823052302130) = box27704_4_gram12_run0 :=
  box27704_4_gram12_run0_eq

def box27704_4_gram12 : Tree 12 := .close 32 0x527454b352b342b37563b482b382738276427342435154b042b0b4505320541042a7a2b582b552b3b263b053b482b0325032b451854154214380823052302130
private theorem box27704_4_gram12_checked : box27704_4_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram12_run (by decide +kernel)

private def box27704_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram11_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130))).map Grid.toRows)
private def box27704_4_gram13_run0 : Option (Grid 12) := box27704_4_gram13_run0Rows.map Grid.ofRows
private theorem box27704_4_gram13_run0_eq : (box27704_4_gram11_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130)) = box27704_4_gram13_run0 := by decide +kernel

private theorem box27704_4_gram13_run : box27704_4_gram11_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130) = box27704_4_gram13_run0 :=
  box27704_4_gram13_run0_eq

def box27704_4_gram13 : Tree 12 := .close 5 0x42a7a281428182302130
private theorem box27704_4_gram13_checked : box27704_4_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram13_run (by decide +kernel)

def box27704_4_gram11 : Tree 12 := .split 12 0x849042a7b481a48142814081849040818490908382308130 2 3 (34495565981653) box27704_4_gram12 box27704_4_gram13
private theorem box27704_4_gram11_checked : box27704_4_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram11_run box27704_4_gram11_left_eq box27704_4_gram11_right_eq box27704_4_gram12_checked box27704_4_gram13_checked

def box27704_4_gram9 : Tree 12 := .split 14 0xa251a0515410a1b55032ba81b05152b3b132b03252b6b26352302130 0 8 (91174383340237) box27704_4_gram10 box27704_4_gram11
private theorem box27704_4_gram9_checked : box27704_4_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram9_run box27704_4_gram9_left_eq box27704_4_gram9_right_eq box27704_4_gram10_checked box27704_4_gram11_checked

private def box27704_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram8_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_4_gram14_run0 : Option (Grid 12) := box27704_4_gram14_run0Rows.map Grid.ofRows
private theorem box27704_4_gram14_run0_eq : (box27704_4_gram8_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_4_gram14_run0 := by decide +kernel

private theorem box27704_4_gram14_run : box27704_4_gram8_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_4_gram14_run0 :=
  box27704_4_gram14_run0_eq

private def box27704_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram14_run0 0 0 0 8 (91174383340237) false).map Grid.toRows)
private def box27704_4_gram14_left : Option (Grid 12) := box27704_4_gram14_leftRows.map Grid.ofRows
private theorem box27704_4_gram14_left_eq : splitChild? row27704Orientation.signs box27704_4_gram14_run0 0 0 0 8 (91174383340237) false = box27704_4_gram14_left := by decide +kernel

private def box27704_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram14_run0 0 0 0 8 (91174383340237) true).map Grid.toRows)
private def box27704_4_gram14_right : Option (Grid 12) := box27704_4_gram14_rightRows.map Grid.ofRows
private theorem box27704_4_gram14_right_eq : splitChild? row27704Orientation.signs box27704_4_gram14_run0 0 0 0 8 (91174383340237) true = box27704_4_gram14_right := by decide +kernel

private def box27704_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram14_left.bind (run row27704Orientation.signs 7 0x42a7a481a2814281849082308130))).map Grid.toRows)
private def box27704_4_gram15_run0 : Option (Grid 12) := box27704_4_gram15_run0Rows.map Grid.ofRows
private theorem box27704_4_gram15_run0_eq : (box27704_4_gram14_left.bind (run row27704Orientation.signs 7 0x42a7a481a2814281849082308130)) = box27704_4_gram15_run0 := by decide +kernel

private theorem box27704_4_gram15_run : box27704_4_gram14_left.bind (run row27704Orientation.signs 7 0x42a7a481a2814281849082308130) = box27704_4_gram15_run0 :=
  box27704_4_gram15_run0_eq

def box27704_4_gram15 : Tree 12 := .close 7 0x42a7a481a2814281849082308130
private theorem box27704_4_gram15_checked : box27704_4_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram15_run (by decide +kernel)

private def box27704_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram14_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130))).map Grid.toRows)
private def box27704_4_gram16_run0 : Option (Grid 12) := box27704_4_gram16_run0Rows.map Grid.ofRows
private theorem box27704_4_gram16_run0_eq : (box27704_4_gram14_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130)) = box27704_4_gram16_run0 := by decide +kernel

private theorem box27704_4_gram16_run : box27704_4_gram14_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130) = box27704_4_gram16_run0 :=
  box27704_4_gram16_run0_eq

def box27704_4_gram16 : Tree 12 := .close 6 0x42a7a481a281428182308130
private theorem box27704_4_gram16_checked : box27704_4_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram16_run (by decide +kernel)

def box27704_4_gram14 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (91174383340237) box27704_4_gram15 box27704_4_gram16
private theorem box27704_4_gram14_checked : box27704_4_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram14_run box27704_4_gram14_left_eq box27704_4_gram14_right_eq box27704_4_gram15_checked box27704_4_gram16_checked

def box27704_4_gram8 : Tree 12 := .split 1 0x9083 2 3 (51086192035396) box27704_4_gram9 box27704_4_gram14
private theorem box27704_4_gram8_checked : box27704_4_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram8_run box27704_4_gram8_left_eq box27704_4_gram8_right_eq box27704_4_gram9_checked box27704_4_gram14_checked

def box27704_4_gram2 : Tree 12 := .split 0 0x0 0 8 (68282247473649) box27704_4_gram3 box27704_4_gram8
private theorem box27704_4_gram2_checked : box27704_4_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram2_run box27704_4_gram2_left_eq box27704_4_gram2_right_eq box27704_4_gram3_checked box27704_4_gram8_checked

private def box27704_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram1_right.bind (run row27704Orientation.signs 26 0xa1b54281526121303210b1326132ba812130b263b13261203210b2636053502121303210b2655263523121303210213032102130))).map Grid.toRows)
private def box27704_4_gram17_run0 : Option (Grid 12) := box27704_4_gram17_run0Rows.map Grid.ofRows
private theorem box27704_4_gram17_run0_eq : (box27704_4_gram1_right.bind (run row27704Orientation.signs 26 0xa1b54281526121303210b1326132ba812130b263b13261203210b2636053502121303210b2655263523121303210213032102130)) = box27704_4_gram17_run0 := by decide +kernel

private theorem box27704_4_gram17_run : box27704_4_gram1_right.bind (run row27704Orientation.signs 26 0xa1b54281526121303210b1326132ba812130b263b13261203210b2636053502121303210b2655263523121303210213032102130) = box27704_4_gram17_run0 :=
  box27704_4_gram17_run0_eq

private def box27704_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram17_run0 0 0 0 8 (68282247473649) false).map Grid.toRows)
private def box27704_4_gram17_left : Option (Grid 12) := box27704_4_gram17_leftRows.map Grid.ofRows
private theorem box27704_4_gram17_left_eq : splitChild? row27704Orientation.signs box27704_4_gram17_run0 0 0 0 8 (68282247473649) false = box27704_4_gram17_left := by decide +kernel

private def box27704_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram17_run0 0 0 0 8 (68282247473649) true).map Grid.toRows)
private def box27704_4_gram17_right : Option (Grid 12) := box27704_4_gram17_rightRows.map Grid.ofRows
private theorem box27704_4_gram17_right_eq : splitChild? row27704Orientation.signs box27704_4_gram17_run0 0 0 0 8 (68282247473649) true = box27704_4_gram17_right := by decide +kernel

private def box27704_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram17_left.bind (run row27704Orientation.signs 16 0x849095404081542184904281a0814081a0519541923154215021849091808230))).map Grid.toRows)
private def box27704_4_gram18_run0 : Option (Grid 12) := box27704_4_gram18_run0Rows.map Grid.ofRows
private theorem box27704_4_gram18_run0_eq : (box27704_4_gram17_left.bind (run row27704Orientation.signs 16 0x849095404081542184904281a0814081a0519541923154215021849091808230)) = box27704_4_gram18_run0 := by decide +kernel

private theorem box27704_4_gram18_run : box27704_4_gram17_left.bind (run row27704Orientation.signs 16 0x849095404081542184904281a0814081a0519541923154215021849091808230) = box27704_4_gram18_run0 :=
  box27704_4_gram18_run0_eq

private def box27704_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram18_run0 0 0 0 8 (45390111607061) false).map Grid.toRows)
private def box27704_4_gram18_left : Option (Grid 12) := box27704_4_gram18_leftRows.map Grid.ofRows
private theorem box27704_4_gram18_left_eq : splitChild? row27704Orientation.signs box27704_4_gram18_run0 0 0 0 8 (45390111607061) false = box27704_4_gram18_left := by decide +kernel

private def box27704_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram18_run0 0 0 0 8 (45390111607061) true).map Grid.toRows)
private def box27704_4_gram18_right : Option (Grid 12) := box27704_4_gram18_rightRows.map Grid.ofRows
private theorem box27704_4_gram18_right_eq : splitChild? row27704Orientation.signs box27704_4_gram18_run0 0 0 0 8 (45390111607061) true = box27704_4_gram18_right := by decide +kernel

private def box27704_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram18_left.bind (run row27704Orientation.signs 30 0x42a74281a261a621a480a6b8a095a165a2748193a681a0815041ba2195218490a48091809540a287a1659083b1828742a68142814081862184908230))).map Grid.toRows)
private def box27704_4_gram19_run0 : Option (Grid 12) := box27704_4_gram19_run0Rows.map Grid.ofRows
private theorem box27704_4_gram19_run0_eq : (box27704_4_gram18_left.bind (run row27704Orientation.signs 30 0x42a74281a261a621a480a6b8a095a165a2748193a681a0815041ba2195218490a48091809540a287a1659083b1828742a68142814081862184908230)) = box27704_4_gram19_run0 := by decide +kernel

private theorem box27704_4_gram19_run : box27704_4_gram18_left.bind (run row27704Orientation.signs 30 0x42a74281a261a621a480a6b8a095a165a2748193a681a0815041ba2195218490a48091809540a287a1659083b1828742a68142814081862184908230) = box27704_4_gram19_run0 :=
  box27704_4_gram19_run0_eq

def box27704_4_gram19 : Tree 12 := .close 30 0x42a74281a261a621a480a6b8a095a165a2748193a681a0815041ba2195218490a48091809540a287a1659083b1828742a68142814081862184908230
private theorem box27704_4_gram19_checked : box27704_4_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram19_run (by decide +kernel)

private def box27704_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram18_right.bind (run row27704Orientation.signs 19 0xa084a082a472428140818490a280a095a27490834281a081408195218490a480918082308130))).map Grid.toRows)
private def box27704_4_gram20_run0 : Option (Grid 12) := box27704_4_gram20_run0Rows.map Grid.ofRows
private theorem box27704_4_gram20_run0_eq : (box27704_4_gram18_right.bind (run row27704Orientation.signs 19 0xa084a082a472428140818490a280a095a27490834281a081408195218490a480918082308130)) = box27704_4_gram20_run0 := by decide +kernel

private theorem box27704_4_gram20_run : box27704_4_gram18_right.bind (run row27704Orientation.signs 19 0xa084a082a472428140818490a280a095a27490834281a081408195218490a480918082308130) = box27704_4_gram20_run0 :=
  box27704_4_gram20_run0_eq

def box27704_4_gram20 : Tree 12 := .close 19 0xa084a082a472428140818490a280a095a27490834281a081408195218490a480918082308130
private theorem box27704_4_gram20_checked : box27704_4_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram20_run (by decide +kernel)

def box27704_4_gram18 : Tree 12 := .split 16 0x849095404081542184904281a0814081a0519541923154215021849091808230 0 8 (45390111607061) box27704_4_gram19 box27704_4_gram20
private theorem box27704_4_gram18_checked : box27704_4_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram18_run box27704_4_gram18_left_eq box27704_4_gram18_right_eq box27704_4_gram19_checked box27704_4_gram20_checked

private def box27704_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram17_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27704_4_gram21_run0 : Option (Grid 12) := box27704_4_gram21_run0Rows.map Grid.ofRows
private theorem box27704_4_gram21_run0_eq : (box27704_4_gram17_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_4_gram21_run0 := by decide +kernel

private theorem box27704_4_gram21_run : box27704_4_gram17_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_4_gram21_run0 :=
  box27704_4_gram21_run0_eq

private def box27704_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram21_run0 0 0 0 8 (91174383340237) false).map Grid.toRows)
private def box27704_4_gram21_left : Option (Grid 12) := box27704_4_gram21_leftRows.map Grid.ofRows
private theorem box27704_4_gram21_left_eq : splitChild? row27704Orientation.signs box27704_4_gram21_run0 0 0 0 8 (91174383340237) false = box27704_4_gram21_left := by decide +kernel

private def box27704_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram21_run0 0 0 0 8 (91174383340237) true).map Grid.toRows)
private def box27704_4_gram21_right : Option (Grid 12) := box27704_4_gram21_rightRows.map Grid.ofRows
private theorem box27704_4_gram21_right_eq : splitChild? row27704Orientation.signs box27704_4_gram21_run0 0 0 0 8 (91174383340237) true = box27704_4_gram21_right := by decide +kernel

private def box27704_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram21_left.bind (run row27704Orientation.signs 16 0x82a5a274a472a281428185415421a4908490a2839083a0824281408182308130))).map Grid.toRows)
private def box27704_4_gram22_run0 : Option (Grid 12) := box27704_4_gram22_run0Rows.map Grid.ofRows
private theorem box27704_4_gram22_run0_eq : (box27704_4_gram21_left.bind (run row27704Orientation.signs 16 0x82a5a274a472a281428185415421a4908490a2839083a0824281408182308130)) = box27704_4_gram22_run0 := by decide +kernel

private theorem box27704_4_gram22_run : box27704_4_gram21_left.bind (run row27704Orientation.signs 16 0x82a5a274a472a281428185415421a4908490a2839083a0824281408182308130) = box27704_4_gram22_run0 :=
  box27704_4_gram22_run0_eq

def box27704_4_gram22 : Tree 12 := .close 16 0x82a5a274a472a281428185415421a4908490a2839083a0824281408182308130
private theorem box27704_4_gram22_checked : box27704_4_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram22_run (by decide +kernel)

private def box27704_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram21_right.bind (run row27704Orientation.signs 12 0xa274a472a2814281a490a283a0839083a082408182308130))).map Grid.toRows)
private def box27704_4_gram23_run0 : Option (Grid 12) := box27704_4_gram23_run0Rows.map Grid.ofRows
private theorem box27704_4_gram23_run0_eq : (box27704_4_gram21_right.bind (run row27704Orientation.signs 12 0xa274a472a2814281a490a283a0839083a082408182308130)) = box27704_4_gram23_run0 := by decide +kernel

private theorem box27704_4_gram23_run : box27704_4_gram21_right.bind (run row27704Orientation.signs 12 0xa274a472a2814281a490a283a0839083a082408182308130) = box27704_4_gram23_run0 :=
  box27704_4_gram23_run0_eq

def box27704_4_gram23 : Tree 12 := .close 12 0xa274a472a2814281a490a283a0839083a082408182308130
private theorem box27704_4_gram23_checked : box27704_4_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram23_run (by decide +kernel)

def box27704_4_gram21 : Tree 12 := .split 1 0xa083 0 8 (91174383340237) box27704_4_gram22 box27704_4_gram23
private theorem box27704_4_gram21_checked : box27704_4_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram21_run box27704_4_gram21_left_eq box27704_4_gram21_right_eq box27704_4_gram22_checked box27704_4_gram23_checked

def box27704_4_gram17 : Tree 12 := .split 26 0xa1b54281526121303210b1326132ba812130b263b13261203210b2636053502121303210b2655263523121303210213032102130 0 8 (68282247473649) box27704_4_gram18 box27704_4_gram21
private theorem box27704_4_gram17_checked : box27704_4_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram17_run box27704_4_gram17_left_eq box27704_4_gram17_right_eq box27704_4_gram18_checked box27704_4_gram21_checked

def box27704_4_gram1 : Tree 12 := .split 0 0x0 2 3 (84267444142883) box27704_4_gram2 box27704_4_gram17
private theorem box27704_4_gram1_checked : box27704_4_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram1_run box27704_4_gram1_left_eq box27704_4_gram1_right_eq box27704_4_gram2_checked box27704_4_gram17_checked

private theorem box27704_4_gram24_run : box27704_4_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_4_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_4_gram0_right

private def box27704_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram0_right 0 0 2 3 (84267444142883) false).map Grid.toRows)
private def box27704_4_gram24_left : Option (Grid 12) := box27704_4_gram24_leftRows.map Grid.ofRows
private theorem box27704_4_gram24_left_eq : splitChild? row27704Orientation.signs box27704_4_gram0_right 0 0 2 3 (84267444142883) false = box27704_4_gram24_left := by decide +kernel

private def box27704_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram0_right 0 0 2 3 (84267444142883) true).map Grid.toRows)
private def box27704_4_gram24_right : Option (Grid 12) := box27704_4_gram24_rightRows.map Grid.ofRows
private theorem box27704_4_gram24_right_eq : splitChild? row27704Orientation.signs box27704_4_gram0_right 0 0 2 3 (84267444142883) true = box27704_4_gram24_right := by decide +kernel

private def box27704_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram24_left.bind (run row27704Orientation.signs 2 0x82b32130))).map Grid.toRows)
private def box27704_4_gram25_run0 : Option (Grid 12) := box27704_4_gram25_run0Rows.map Grid.ofRows
private theorem box27704_4_gram25_run0_eq : (box27704_4_gram24_left.bind (run row27704Orientation.signs 2 0x82b32130)) = box27704_4_gram25_run0 := by decide +kernel

private theorem box27704_4_gram25_run : box27704_4_gram24_left.bind (run row27704Orientation.signs 2 0x82b32130) = box27704_4_gram25_run0 :=
  box27704_4_gram25_run0_eq

private def box27704_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram25_run0 0 0 0 8 (159850790940001) false).map Grid.toRows)
private def box27704_4_gram25_left : Option (Grid 12) := box27704_4_gram25_leftRows.map Grid.ofRows
private theorem box27704_4_gram25_left_eq : splitChild? row27704Orientation.signs box27704_4_gram25_run0 0 0 0 8 (159850790940001) false = box27704_4_gram25_left := by decide +kernel

private def box27704_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram25_run0 0 0 0 8 (159850790940001) true).map Grid.toRows)
private def box27704_4_gram25_right : Option (Grid 12) := box27704_4_gram25_rightRows.map Grid.ofRows
private theorem box27704_4_gram25_right_eq : splitChild? row27704Orientation.signs box27704_4_gram25_run0 0 0 0 8 (159850790940001) true = box27704_4_gram25_right := by decide +kernel

private def box27704_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram25_left.bind (run row27704Orientation.signs 3 0xa08390834380))).map Grid.toRows)
private def box27704_4_gram26_run0 : Option (Grid 12) := box27704_4_gram26_run0Rows.map Grid.ofRows
private theorem box27704_4_gram26_run0_eq : (box27704_4_gram25_left.bind (run row27704Orientation.signs 3 0xa08390834380)) = box27704_4_gram26_run0 := by decide +kernel

private theorem box27704_4_gram26_run : box27704_4_gram25_left.bind (run row27704Orientation.signs 3 0xa08390834380) = box27704_4_gram26_run0 :=
  box27704_4_gram26_run0_eq

private def box27704_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram26_run0 0 0 2 3 (51086192035396) false).map Grid.toRows)
private def box27704_4_gram26_left : Option (Grid 12) := box27704_4_gram26_leftRows.map Grid.ofRows
private theorem box27704_4_gram26_left_eq : splitChild? row27704Orientation.signs box27704_4_gram26_run0 0 0 2 3 (51086192035396) false = box27704_4_gram26_left := by decide +kernel

private def box27704_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram26_run0 0 0 2 3 (51086192035396) true).map Grid.toRows)
private def box27704_4_gram26_right : Option (Grid 12) := box27704_4_gram26_rightRows.map Grid.ofRows
private theorem box27704_4_gram26_right_eq : splitChild? row27704Orientation.signs box27704_4_gram26_run0 0 0 2 3 (51086192035396) true = box27704_4_gram26_right := by decide +kernel

private def box27704_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram26_left.bind (run row27704Orientation.signs 9 0xa1b5ba81b051b1322153503252b352b6b263))).map Grid.toRows)
private def box27704_4_gram27_run0 : Option (Grid 12) := box27704_4_gram27_run0Rows.map Grid.ofRows
private theorem box27704_4_gram27_run0_eq : (box27704_4_gram26_left.bind (run row27704Orientation.signs 9 0xa1b5ba81b051b1322153503252b352b6b263)) = box27704_4_gram27_run0 := by decide +kernel

private theorem box27704_4_gram27_run : box27704_4_gram26_left.bind (run row27704Orientation.signs 9 0xa1b5ba81b051b1322153503252b352b6b263) = box27704_4_gram27_run0 :=
  box27704_4_gram27_run0_eq

private def box27704_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram27_run0 0 0 0 8 (136958655073413) false).map Grid.toRows)
private def box27704_4_gram27_left : Option (Grid 12) := box27704_4_gram27_leftRows.map Grid.ofRows
private theorem box27704_4_gram27_left_eq : splitChild? row27704Orientation.signs box27704_4_gram27_run0 0 0 0 8 (136958655073413) false = box27704_4_gram27_left := by decide +kernel

private def box27704_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram27_run0 0 0 0 8 (136958655073413) true).map Grid.toRows)
private def box27704_4_gram27_right : Option (Grid 12) := box27704_4_gram27_rightRows.map Grid.ofRows
private theorem box27704_4_gram27_right_eq : splitChild? row27704Orientation.signs box27704_4_gram27_run0 0 0 0 8 (136958655073413) true = box27704_4_gram27_right := by decide +kernel

private def box27704_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram27_left.bind (run row27704Orientation.signs 3 0xb481a4818130))).map Grid.toRows)
private def box27704_4_gram28_run0 : Option (Grid 12) := box27704_4_gram28_run0Rows.map Grid.ofRows
private theorem box27704_4_gram28_run0_eq : (box27704_4_gram27_left.bind (run row27704Orientation.signs 3 0xb481a4818130)) = box27704_4_gram28_run0 := by decide +kernel

private theorem box27704_4_gram28_run : box27704_4_gram27_left.bind (run row27704Orientation.signs 3 0xb481a4818130) = box27704_4_gram28_run0 :=
  box27704_4_gram28_run0_eq

private def box27704_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram28_run0 0 0 2 3 (34495565981653) false).map Grid.toRows)
private def box27704_4_gram28_left : Option (Grid 12) := box27704_4_gram28_leftRows.map Grid.ofRows
private theorem box27704_4_gram28_left_eq : splitChild? row27704Orientation.signs box27704_4_gram28_run0 0 0 2 3 (34495565981653) false = box27704_4_gram28_left := by decide +kernel

private def box27704_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram28_run0 0 0 2 3 (34495565981653) true).map Grid.toRows)
private def box27704_4_gram28_right : Option (Grid 12) := box27704_4_gram28_rightRows.map Grid.ofRows
private theorem box27704_4_gram28_right_eq : splitChild? row27704Orientation.signs box27704_4_gram28_run0 0 0 2 3 (34495565981653) true = box27704_4_gram28_right := by decide +kernel

private def box27704_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram28_left.bind (run row27704Orientation.signs 31 0x82a5a28582b4a27485b2a4728532a481854142b0b450825085305320541042a7a2b5a1b552b3b263b053b482b132b03250324281b4515421823052302130))).map Grid.toRows)
private def box27704_4_gram29_run0 : Option (Grid 12) := box27704_4_gram29_run0Rows.map Grid.ofRows
private theorem box27704_4_gram29_run0_eq : (box27704_4_gram28_left.bind (run row27704Orientation.signs 31 0x82a5a28582b4a27485b2a4728532a481854142b0b450825085305320541042a7a2b5a1b552b3b263b053b482b132b03250324281b4515421823052302130)) = box27704_4_gram29_run0 := by decide +kernel

private theorem box27704_4_gram29_run : box27704_4_gram28_left.bind (run row27704Orientation.signs 31 0x82a5a28582b4a27485b2a4728532a481854142b0b450825085305320541042a7a2b5a1b552b3b263b053b482b132b03250324281b4515421823052302130) = box27704_4_gram29_run0 :=
  box27704_4_gram29_run0_eq

def box27704_4_gram29 : Tree 12 := .close 31 0x82a5a28582b4a27485b2a4728532a481854142b0b450825085305320541042a7a2b5a1b552b3b263b053b482b132b03250324281b4515421823052302130
private theorem box27704_4_gram29_checked : box27704_4_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram29_run (by decide +kernel)

private def box27704_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram28_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130))).map Grid.toRows)
private def box27704_4_gram30_run0 : Option (Grid 12) := box27704_4_gram30_run0Rows.map Grid.ofRows
private theorem box27704_4_gram30_run0_eq : (box27704_4_gram28_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130)) = box27704_4_gram30_run0 := by decide +kernel

private theorem box27704_4_gram30_run : box27704_4_gram28_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130) = box27704_4_gram30_run0 :=
  box27704_4_gram30_run0_eq

def box27704_4_gram30 : Tree 12 := .close 5 0x42a7a281428182302130
private theorem box27704_4_gram30_checked : box27704_4_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram30_run (by decide +kernel)

def box27704_4_gram28 : Tree 12 := .split 3 0xb481a4818130 2 3 (34495565981653) box27704_4_gram29 box27704_4_gram30
private theorem box27704_4_gram28_checked : box27704_4_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram28_run box27704_4_gram28_left_eq box27704_4_gram28_right_eq box27704_4_gram29_checked box27704_4_gram30_checked

private def box27704_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram27_right.bind (run row27704Orientation.signs 32 0x40b550b3b053b482b382b0825082543254b05280824042a7b4328091a481a2818490914082309130b09842a7a1b581939083ba328091a481a2814081a380914082309130a1b58193b4839083ba32a0918091a981a28140818490a3809140a1b58193ba32a091a281b45185414031a38091404391a091409191409130541090834081423184904380918082308130))).map Grid.toRows)
private def box27704_4_gram31_run0 : Option (Grid 12) := box27704_4_gram31_run0Rows.map Grid.ofRows
private theorem box27704_4_gram31_run0_eq : (box27704_4_gram27_right.bind (run row27704Orientation.signs 32 0x40b550b3b053b482b382b0825082543254b05280824042a7b4328091a481a2818490914082309130b09842a7a1b581939083ba328091a481a2814081a380914082309130a1b58193b4839083ba32a0918091a981a28140818490a3809140a1b58193ba32a091a281b45185414031a38091404391a091409191409130541090834081423184904380918082308130)) = box27704_4_gram31_run0 := by decide +kernel

private def box27704_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram31_run0.bind (run row27704Orientation.signs 32 0x40b550b3b053b482b382b0825082543254b05280824042a7b4328091a481a2818490914082309130b09842a7a1b581939083ba328091a481a2814081a380914082309130a1b58193b4839083ba32))).map Grid.toRows)
private def box27704_4_gram31_run32 : Option (Grid 12) := box27704_4_gram31_run32Rows.map Grid.ofRows
private theorem box27704_4_gram31_run32_eq : (box27704_4_gram31_run0.bind (run row27704Orientation.signs 32 0x40b550b3b053b482b382b0825082543254b05280824042a7b4328091a481a2818490914082309130b09842a7a1b581939083ba328091a481a2814081a380914082309130a1b58193b4839083ba32)) = box27704_4_gram31_run32 := by decide +kernel

private def box27704_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram31_run32.bind (run row27704Orientation.signs 7 0x40b550b3b053b482b382b0825082))).map Grid.toRows)
private def box27704_4_gram31_run64 : Option (Grid 12) := box27704_4_gram31_run64Rows.map Grid.ofRows
private theorem box27704_4_gram31_run64_eq : (box27704_4_gram31_run32.bind (run row27704Orientation.signs 7 0x40b550b3b053b482b382b0825082)) = box27704_4_gram31_run64 := by decide +kernel

private theorem box27704_4_gram31_run : box27704_4_gram27_right.bind (run row27704Orientation.signs 71 0x40b550b3b053b482b382b0825082543254b05280824042a7b4328091a481a2818490914082309130b09842a7a1b581939083ba328091a481a2814081a380914082309130a1b58193b4839083ba32a0918091a981a28140818490a3809140a1b58193ba32a091a281b45185414031a38091404391a091409191409130541090834081423184904380918082308130) = box27704_4_gram31_run64 :=
  run_from_eq row27704Orientation.signs 32 39 0x40b550b3b053b482b382b0825082543254b05280824042a7b4328091a481a2818490914082309130b09842a7a1b581939083ba328091a481a2814081a380914082309130a1b58193b4839083ba32a0918091a981a28140818490a3809140a1b58193ba32a091a281b45185414031a38091404391a091409191409130541090834081423184904380918082308130 box27704_4_gram31_run0_eq (run_from_eq row27704Orientation.signs 32 7 0x40b550b3b053b482b382b0825082543254b05280824042a7b4328091a481a2818490914082309130b09842a7a1b581939083ba328091a481a2814081a380914082309130a1b58193b4839083ba32 box27704_4_gram31_run32_eq (box27704_4_gram31_run64_eq))

def box27704_4_gram31 : Tree 12 := .close 71 0x40b550b3b053b482b382b0825082543254b05280824042a7b4328091a481a2818490914082309130b09842a7a1b581939083ba328091a481a2814081a380914082309130a1b58193b4839083ba32a0918091a981a28140818490a3809140a1b58193ba32a091a281b45185414031a38091404391a091409191409130541090834081423184904380918082308130
private theorem box27704_4_gram31_checked : box27704_4_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram31_run (by decide +kernel)

def box27704_4_gram27 : Tree 12 := .split 9 0xa1b5ba81b051b1322153503252b352b6b263 0 8 (136958655073413) box27704_4_gram28 box27704_4_gram31
private theorem box27704_4_gram27_checked : box27704_4_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram27_run box27704_4_gram27_left_eq box27704_4_gram27_right_eq box27704_4_gram28_checked box27704_4_gram31_checked

private def box27704_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram26_right.bind (run row27704Orientation.signs 6 0xa1b5ba81b132b26342312130))).map Grid.toRows)
private def box27704_4_gram32_run0 : Option (Grid 12) := box27704_4_gram32_run0Rows.map Grid.ofRows
private theorem box27704_4_gram32_run0_eq : (box27704_4_gram26_right.bind (run row27704Orientation.signs 6 0xa1b5ba81b132b26342312130)) = box27704_4_gram32_run0 := by decide +kernel

private theorem box27704_4_gram32_run : box27704_4_gram26_right.bind (run row27704Orientation.signs 6 0xa1b5ba81b132b26342312130) = box27704_4_gram32_run0 :=
  box27704_4_gram32_run0_eq

private def box27704_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram32_run0 0 0 0 8 (136958655073413) false).map Grid.toRows)
private def box27704_4_gram32_left : Option (Grid 12) := box27704_4_gram32_leftRows.map Grid.ofRows
private theorem box27704_4_gram32_left_eq : splitChild? row27704Orientation.signs box27704_4_gram32_run0 0 0 0 8 (136958655073413) false = box27704_4_gram32_left := by decide +kernel

private def box27704_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram32_run0 0 0 0 8 (136958655073413) true).map Grid.toRows)
private def box27704_4_gram32_right : Option (Grid 12) := box27704_4_gram32_rightRows.map Grid.ofRows
private theorem box27704_4_gram32_right_eq : splitChild? row27704Orientation.signs box27704_4_gram32_run0 0 0 0 8 (136958655073413) true = box27704_4_gram32_right := by decide +kernel

private def box27704_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram32_left.bind (run row27704Orientation.signs 6 0x42a7a481a281a28082308130))).map Grid.toRows)
private def box27704_4_gram33_run0 : Option (Grid 12) := box27704_4_gram33_run0Rows.map Grid.ofRows
private theorem box27704_4_gram33_run0_eq : (box27704_4_gram32_left.bind (run row27704Orientation.signs 6 0x42a7a481a281a28082308130)) = box27704_4_gram33_run0 := by decide +kernel

private theorem box27704_4_gram33_run : box27704_4_gram32_left.bind (run row27704Orientation.signs 6 0x42a7a481a281a28082308130) = box27704_4_gram33_run0 :=
  box27704_4_gram33_run0_eq

def box27704_4_gram33 : Tree 12 := .close 6 0x42a7a481a281a28082308130
private theorem box27704_4_gram33_checked : box27704_4_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram33_run (by decide +kernel)

private def box27704_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram32_right.bind (run row27704Orientation.signs 8 0x42a7a472a481a2818490a28082308130))).map Grid.toRows)
private def box27704_4_gram34_run0 : Option (Grid 12) := box27704_4_gram34_run0Rows.map Grid.ofRows
private theorem box27704_4_gram34_run0_eq : (box27704_4_gram32_right.bind (run row27704Orientation.signs 8 0x42a7a472a481a2818490a28082308130)) = box27704_4_gram34_run0 := by decide +kernel

private theorem box27704_4_gram34_run : box27704_4_gram32_right.bind (run row27704Orientation.signs 8 0x42a7a472a481a2818490a28082308130) = box27704_4_gram34_run0 :=
  box27704_4_gram34_run0_eq

def box27704_4_gram34 : Tree 12 := .close 8 0x42a7a472a481a2818490a28082308130
private theorem box27704_4_gram34_checked : box27704_4_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram34_run (by decide +kernel)

def box27704_4_gram32 : Tree 12 := .split 6 0xa1b5ba81b132b26342312130 0 8 (136958655073413) box27704_4_gram33 box27704_4_gram34
private theorem box27704_4_gram32_checked : box27704_4_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram32_run box27704_4_gram32_left_eq box27704_4_gram32_right_eq box27704_4_gram33_checked box27704_4_gram34_checked

def box27704_4_gram26 : Tree 12 := .split 3 0xa08390834380 2 3 (51086192035396) box27704_4_gram27 box27704_4_gram32
private theorem box27704_4_gram26_checked : box27704_4_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram26_run box27704_4_gram26_left_eq box27704_4_gram26_right_eq box27704_4_gram27_checked box27704_4_gram32_checked

private def box27704_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram25_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230))).map Grid.toRows)
private def box27704_4_gram35_run0 : Option (Grid 12) := box27704_4_gram35_run0Rows.map Grid.ofRows
private theorem box27704_4_gram35_run0_eq : (box27704_4_gram25_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230)) = box27704_4_gram35_run0 := by decide +kernel

private theorem box27704_4_gram35_run : box27704_4_gram25_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230) = box27704_4_gram35_run0 :=
  box27704_4_gram35_run0_eq

private def box27704_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram35_run0 0 0 2 3 (51086192035396) false).map Grid.toRows)
private def box27704_4_gram35_left : Option (Grid 12) := box27704_4_gram35_leftRows.map Grid.ofRows
private theorem box27704_4_gram35_left_eq : splitChild? row27704Orientation.signs box27704_4_gram35_run0 0 0 2 3 (51086192035396) false = box27704_4_gram35_left := by decide +kernel

private def box27704_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram35_run0 0 0 2 3 (51086192035396) true).map Grid.toRows)
private def box27704_4_gram35_right : Option (Grid 12) := box27704_4_gram35_rightRows.map Grid.ofRows
private theorem box27704_4_gram35_right_eq : splitChild? row27704Orientation.signs box27704_4_gram35_run0 0 0 2 3 (51086192035396) true = box27704_4_gram35_right := by decide +kernel

private theorem box27704_4_gram36_run : box27704_4_gram35_left.bind (run row27704Orientation.signs 0 0x0) = box27704_4_gram35_left :=
  run_from_zero row27704Orientation.signs 0 box27704_4_gram35_left

private def box27704_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram35_left 0 0 0 8 (182742926806589) false).map Grid.toRows)
private def box27704_4_gram36_left : Option (Grid 12) := box27704_4_gram36_leftRows.map Grid.ofRows
private theorem box27704_4_gram36_left_eq : splitChild? row27704Orientation.signs box27704_4_gram35_left 0 0 0 8 (182742926806589) false = box27704_4_gram36_left := by decide +kernel

private def box27704_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_4_gram35_left 0 0 0 8 (182742926806589) true).map Grid.toRows)
private def box27704_4_gram36_right : Option (Grid 12) := box27704_4_gram36_rightRows.map Grid.ofRows
private theorem box27704_4_gram36_right_eq : splitChild? row27704Orientation.signs box27704_4_gram35_left 0 0 0 8 (182742926806589) true = box27704_4_gram36_right := by decide +kernel

private def box27704_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram36_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_4_gram37_run0 : Option (Grid 12) := box27704_4_gram37_run0Rows.map Grid.ofRows
private theorem box27704_4_gram37_run0_eq : (box27704_4_gram36_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_4_gram37_run0 := by decide +kernel

private theorem box27704_4_gram37_run : box27704_4_gram36_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_4_gram37_run0 :=
  box27704_4_gram37_run0_eq

def box27704_4_gram37 : Tree 12 := .close 3 0x109391808130
private theorem box27704_4_gram37_checked : box27704_4_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box27704_4_gram37_run (by decide +kernel)

private def box27704_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram36_right.bind (run row27704Orientation.signs 3 0x983181909180))).map Grid.toRows)
private def box27704_4_gram38_run0 : Option (Grid 12) := box27704_4_gram38_run0Rows.map Grid.ofRows
private theorem box27704_4_gram38_run0_eq : (box27704_4_gram36_right.bind (run row27704Orientation.signs 3 0x983181909180)) = box27704_4_gram38_run0 := by decide +kernel

private theorem box27704_4_gram38_run : box27704_4_gram36_right.bind (run row27704Orientation.signs 3 0x983181909180) = box27704_4_gram38_run0 :=
  box27704_4_gram38_run0_eq

def box27704_4_gram38 : Tree 12 := .close 3 0x983181909180
private theorem box27704_4_gram38_checked : box27704_4_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram38_run (by decide +kernel)

def box27704_4_gram36 : Tree 12 := .split 0 0x0 0 8 (182742926806589) box27704_4_gram37 box27704_4_gram38
private theorem box27704_4_gram36_checked : box27704_4_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram35_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram36_run box27704_4_gram36_left_eq box27704_4_gram36_right_eq box27704_4_gram37_checked box27704_4_gram38_checked

private def box27704_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram35_right.bind (run row27704Orientation.signs 11 0xb38232b0b230823032b8b283b083b382b02182302130))).map Grid.toRows)
private def box27704_4_gram39_run0 : Option (Grid 12) := box27704_4_gram39_run0Rows.map Grid.ofRows
private theorem box27704_4_gram39_run0_eq : (box27704_4_gram35_right.bind (run row27704Orientation.signs 11 0xb38232b0b230823032b8b283b083b382b02182302130)) = box27704_4_gram39_run0 := by decide +kernel

private theorem box27704_4_gram39_run : box27704_4_gram35_right.bind (run row27704Orientation.signs 11 0xb38232b0b230823032b8b283b083b382b02182302130) = box27704_4_gram39_run0 :=
  box27704_4_gram39_run0_eq

def box27704_4_gram39 : Tree 12 := .close 11 0xb38232b0b230823032b8b283b083b382b02182302130
private theorem box27704_4_gram39_checked : box27704_4_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram39_run (by decide +kernel)

def box27704_4_gram35 : Tree 12 := .split 6 0xb132b2639140b28390838230 2 3 (51086192035396) box27704_4_gram36 box27704_4_gram39
private theorem box27704_4_gram35_checked : box27704_4_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram35_run box27704_4_gram35_left_eq box27704_4_gram35_right_eq box27704_4_gram36_checked box27704_4_gram39_checked

def box27704_4_gram25 : Tree 12 := .split 2 0x82b32130 0 8 (159850790940001) box27704_4_gram26 box27704_4_gram35
private theorem box27704_4_gram25_checked : box27704_4_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27704_4_gram25_run box27704_4_gram25_left_eq box27704_4_gram25_right_eq box27704_4_gram26_checked box27704_4_gram35_checked

private def box27704_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram24_right.bind (run row27704Orientation.signs 32 0xa421a490a29042a7a1b5a27492839083a092a182a082a472b13281328032a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210a298b98282302130))).map Grid.toRows)
private def box27704_4_gram40_run0 : Option (Grid 12) := box27704_4_gram40_run0Rows.map Grid.ofRows
private theorem box27704_4_gram40_run0_eq : (box27704_4_gram24_right.bind (run row27704Orientation.signs 32 0xa421a490a29042a7a1b5a27492839083a092a182a082a472b13281328032a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210a298b98282302130)) = box27704_4_gram40_run0 := by decide +kernel

private def box27704_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_4_gram40_run0.bind (run row27704Orientation.signs 16 0xa421a490a29042a7a1b5a27492839083a092a182a082a472b13281328032a291))).map Grid.toRows)
private def box27704_4_gram40_run32 : Option (Grid 12) := box27704_4_gram40_run32Rows.map Grid.ofRows
private theorem box27704_4_gram40_run32_eq : (box27704_4_gram40_run0.bind (run row27704Orientation.signs 16 0xa421a490a29042a7a1b5a27492839083a092a182a082a472b13281328032a291)) = box27704_4_gram40_run32 := by decide +kernel

private theorem box27704_4_gram40_run : box27704_4_gram24_right.bind (run row27704Orientation.signs 48 0xa421a490a29042a7a1b5a27492839083a092a182a082a472b13281328032a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210a298b98282302130) = box27704_4_gram40_run32 :=
  run_from_eq row27704Orientation.signs 32 16 0xa421a490a29042a7a1b5a27492839083a092a182a082a472b13281328032a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210a298b98282302130 box27704_4_gram40_run0_eq (box27704_4_gram40_run32_eq)

def box27704_4_gram40 : Tree 12 := .close 48 0xa421a490a29042a7a1b5a27492839083a092a182a082a472b13281328032a291ba8142814231a4904380823021303210a1b582b3b2839283a0839083ba92a192a082b1329132813280322130321082b3b283928321303210a298b98282302130
private theorem box27704_4_gram40_checked : box27704_4_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27704_4_gram40_run (by decide +kernel)

def box27704_4_gram24 : Tree 12 := .split 0 0x0 2 3 (84267444142883) box27704_4_gram25 box27704_4_gram40
private theorem box27704_4_gram24_checked : box27704_4_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_4_gram24_run box27704_4_gram24_left_eq box27704_4_gram24_right_eq box27704_4_gram25_checked box27704_4_gram40_checked

def box27704_4_gram0 : Tree 12 := .split 7 0x3210213032102130a6b5918465b3 0 8 (114066519206825) box27704_4_gram1 box27704_4_gram24
private theorem box27704_4_gram0_checked : box27704_4_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_4_start = true :=
  Tree.checkToFrom_split_eq box27704_4_gram0_run box27704_4_gram0_left_eq box27704_4_gram0_right_eq box27704_4_gram1_checked box27704_4_gram24_checked

def box27704_4 : CoherenceTree 12 := .box box27704_4_gram0

theorem box27704_4_checked : box27704_4.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27704_4_gram0)
    box27704_4_start_eq box27704_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
