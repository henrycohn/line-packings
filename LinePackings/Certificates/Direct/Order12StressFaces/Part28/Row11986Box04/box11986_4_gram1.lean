module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box04.Bounds

/-! # Gram checks for row 11986 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram0_left.bind (run row11986Orientation.signs 5 0xa375a753a053a783a320))).map Grid.toRows)
private def box11986_4_gram1_run0 : Option (Grid 12) := box11986_4_gram1_run0Rows.map Grid.ofRows
private theorem box11986_4_gram1_run0_eq : (box11986_4_gram0_left.bind (run row11986Orientation.signs 5 0xa375a753a053a783a320)) = box11986_4_gram1_run0 := by decide +kernel

private theorem box11986_4_gram1_run : box11986_4_gram0_left.bind (run row11986Orientation.signs 5 0xa375a753a053a783a320) = box11986_4_gram1_run0 :=
  box11986_4_gram1_run0_eq

private def box11986_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram1_run0 0 0 0 10 (-18358495631003) false).map Grid.toRows)
private def box11986_4_gram1_left : Option (Grid 12) := box11986_4_gram1_leftRows.map Grid.ofRows
private theorem box11986_4_gram1_left_eq : splitChild? row11986Orientation.signs box11986_4_gram1_run0 0 0 0 10 (-18358495631003) false = box11986_4_gram1_left := by decide +kernel

private def box11986_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram1_run0 0 0 0 10 (-18358495631003) true).map Grid.toRows)
private def box11986_4_gram1_right : Option (Grid 12) := box11986_4_gram1_rightRows.map Grid.ofRows
private theorem box11986_4_gram1_right_eq : splitChild? row11986Orientation.signs box11986_4_gram1_run0 0 0 0 10 (-18358495631003) true = box11986_4_gram1_right := by decide +kernel

private def box11986_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320))).map Grid.toRows)
private def box11986_4_gram2_run0 : Option (Grid 12) := box11986_4_gram2_run0Rows.map Grid.ofRows
private theorem box11986_4_gram2_run0_eq : (box11986_4_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320)) = box11986_4_gram2_run0 := by decide +kernel

private theorem box11986_4_gram2_run : box11986_4_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320) = box11986_4_gram2_run0 :=
  box11986_4_gram2_run0_eq

def box11986_4_gram2 : Tree 12 := .close 5 0xa320321021a0a130a320
private theorem box11986_4_gram2_checked : box11986_4_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram2_run (by decide +kernel)

private theorem box11986_4_gram3_run : box11986_4_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_4_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_4_gram1_right

private def box11986_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram1_right 0 0 0 5 (82841040179717) false).map Grid.toRows)
private def box11986_4_gram3_left : Option (Grid 12) := box11986_4_gram3_leftRows.map Grid.ofRows
private theorem box11986_4_gram3_left_eq : splitChild? row11986Orientation.signs box11986_4_gram1_right 0 0 0 5 (82841040179717) false = box11986_4_gram3_left := by decide +kernel

private def box11986_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram1_right 0 0 0 5 (82841040179717) true).map Grid.toRows)
private def box11986_4_gram3_right : Option (Grid 12) := box11986_4_gram3_rightRows.map Grid.ofRows
private theorem box11986_4_gram3_right_eq : splitChild? row11986Orientation.signs box11986_4_gram1_right 0 0 0 5 (82841040179717) true = box11986_4_gram3_right := by decide +kernel

private def box11986_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram3_left.bind (run row11986Orientation.signs 13 0x5372723032107285825370538271213032107085815321505130))).map Grid.toRows)
private def box11986_4_gram4_run0 : Option (Grid 12) := box11986_4_gram4_run0Rows.map Grid.ofRows
private theorem box11986_4_gram4_run0_eq : (box11986_4_gram3_left.bind (run row11986Orientation.signs 13 0x5372723032107285825370538271213032107085815321505130)) = box11986_4_gram4_run0 := by decide +kernel

private theorem box11986_4_gram4_run : box11986_4_gram3_left.bind (run row11986Orientation.signs 13 0x5372723032107285825370538271213032107085815321505130) = box11986_4_gram4_run0 :=
  box11986_4_gram4_run0_eq

def box11986_4_gram4 : Tree 12 := .close 13 0x5372723032107285825370538271213032107085815321505130
private theorem box11986_4_gram4_checked : box11986_4_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram4_run (by decide +kernel)

private def box11986_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram3_right.bind (run row11986Orientation.signs 4 0x327050a3a0537053))).map Grid.toRows)
private def box11986_4_gram5_run0 : Option (Grid 12) := box11986_4_gram5_run0Rows.map Grid.ofRows
private theorem box11986_4_gram5_run0_eq : (box11986_4_gram3_right.bind (run row11986Orientation.signs 4 0x327050a3a0537053)) = box11986_4_gram5_run0 := by decide +kernel

private theorem box11986_4_gram5_run : box11986_4_gram3_right.bind (run row11986Orientation.signs 4 0x327050a3a0537053) = box11986_4_gram5_run0 :=
  box11986_4_gram5_run0_eq

private def box11986_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram5_run0 0 0 0 10 (20228536430845) false).map Grid.toRows)
private def box11986_4_gram5_left : Option (Grid 12) := box11986_4_gram5_leftRows.map Grid.ofRows
private theorem box11986_4_gram5_left_eq : splitChild? row11986Orientation.signs box11986_4_gram5_run0 0 0 0 10 (20228536430845) false = box11986_4_gram5_left := by decide +kernel

private def box11986_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram5_run0 0 0 0 10 (20228536430845) true).map Grid.toRows)
private def box11986_4_gram5_right : Option (Grid 12) := box11986_4_gram5_rightRows.map Grid.ofRows
private theorem box11986_4_gram5_right_eq : splitChild? row11986Orientation.signs box11986_4_gram5_run0 0 0 0 10 (20228536430845) true = box11986_4_gram5_right := by decide +kernel

private def box11986_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram5_left.bind (run row11986Orientation.signs 32 0x219792b6728591a4a194a983b27382537253937291727132b971927132a0a980b1808170a250b130a13071302130b320a3203210b3a8b0a8b27672857085a87591a480a350a3a753a25382538153a04182a032a051a021a0a980a850a250a130a320))).map Grid.toRows)
private def box11986_4_gram6_run0 : Option (Grid 12) := box11986_4_gram6_run0Rows.map Grid.ofRows
private theorem box11986_4_gram6_run0_eq : (box11986_4_gram5_left.bind (run row11986Orientation.signs 32 0x219792b6728591a4a194a983b27382537253937291727132b971927132a0a980b1808170a250b130a13071302130b320a3203210b3a8b0a8b27672857085a87591a480a350a3a753a25382538153a04182a032a051a021a0a980a850a250a130a320)) = box11986_4_gram6_run0 := by decide +kernel

private def box11986_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram6_run0.bind (run row11986Orientation.signs 17 0x219792b6728591a4a194a983b27382537253937291727132b971927132a0a980b180))).map Grid.toRows)
private def box11986_4_gram6_run32 : Option (Grid 12) := box11986_4_gram6_run32Rows.map Grid.ofRows
private theorem box11986_4_gram6_run32_eq : (box11986_4_gram6_run0.bind (run row11986Orientation.signs 17 0x219792b6728591a4a194a983b27382537253937291727132b971927132a0a980b180)) = box11986_4_gram6_run32 := by decide +kernel

private theorem box11986_4_gram6_run : box11986_4_gram5_left.bind (run row11986Orientation.signs 49 0x219792b6728591a4a194a983b27382537253937291727132b971927132a0a980b1808170a250b130a13071302130b320a3203210b3a8b0a8b27672857085a87591a480a350a3a753a25382538153a04182a032a051a021a0a980a850a250a130a320) = box11986_4_gram6_run32 :=
  run_from_eq row11986Orientation.signs 32 17 0x219792b6728591a4a194a983b27382537253937291727132b971927132a0a980b1808170a250b130a13071302130b320a3203210b3a8b0a8b27672857085a87591a480a350a3a753a25382538153a04182a032a051a021a0a980a850a250a130a320 box11986_4_gram6_run0_eq (box11986_4_gram6_run32_eq)

def box11986_4_gram6 : Tree 12 := .close 49 0x219792b6728591a4a194a983b27382537253937291727132b971927132a0a980b1808170a250b130a13071302130b320a3203210b3a8b0a8b27672857085a87591a480a350a3a753a25382538153a04182a032a051a021a0a980a850a250a130a320
private theorem box11986_4_gram6_checked : box11986_4_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram6_run (by decide +kernel)

private def box11986_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram5_right.bind (run row11986Orientation.signs 32 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a02130a32043104398728580a350a3a2538253937291727132927184a032a021a02130a320728580a3a2538253713232a02130a320a25332a0a320a25332a021a0a320a25332a0a32091a4a253a94132a0a320728591a4a253825391729271a94132a02130a3207285a253917232a0213091a4a253825340a182a032a0a250a130))).map Grid.toRows)
private def box11986_4_gram7_run0 : Option (Grid 12) := box11986_4_gram7_run0Rows.map Grid.ofRows
private theorem box11986_4_gram7_run0_eq : (box11986_4_gram5_right.bind (run row11986Orientation.signs 32 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a02130a32043104398728580a350a3a2538253937291727132927184a032a021a02130a320728580a3a2538253713232a02130a320a25332a0a320a25332a021a0a320a25332a0a32091a4a253a94132a0a320728591a4a253825391729271a94132a02130a3207285a253917232a0213091a4a253825340a182a032a0a250a130)) = box11986_4_gram7_run0 := by decide +kernel

private def box11986_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram7_run0.bind (run row11986Orientation.signs 32 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a02130a32043104398728580a350a3a2538253937291727132927184a032a021a02130a320728580a3a2538253713232a02130a320a25332a0a320a25332a021a0))).map Grid.toRows)
private def box11986_4_gram7_run32 : Option (Grid 12) := box11986_4_gram7_run32Rows.map Grid.ofRows
private theorem box11986_4_gram7_run32_eq : (box11986_4_gram7_run0.bind (run row11986Orientation.signs 32 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a02130a32043104398728580a350a3a2538253937291727132927184a032a021a02130a320728580a3a2538253713232a02130a320a25332a0a320a25332a021a0)) = box11986_4_gram7_run32 := by decide +kernel

private def box11986_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram7_run32.bind (run row11986Orientation.signs 16 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a0))).map Grid.toRows)
private def box11986_4_gram7_run64 : Option (Grid 12) := box11986_4_gram7_run64Rows.map Grid.ofRows
private theorem box11986_4_gram7_run64_eq : (box11986_4_gram7_run32.bind (run row11986Orientation.signs 16 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a0)) = box11986_4_gram7_run64 := by decide +kernel

private theorem box11986_4_gram7_run : box11986_4_gram5_right.bind (run row11986Orientation.signs 80 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a02130a32043104398728580a350a3a2538253937291727132927184a032a021a02130a320728580a3a2538253713232a02130a320a25332a0a320a25332a021a0a320a25332a0a32091a4a253a94132a0a320728591a4a253825391729271a94132a02130a3207285a253917232a0213091a4a253825340a182a032a0a250a130) = box11986_4_gram7_run64 :=
  run_from_eq row11986Orientation.signs 32 48 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a02130a32043104398728580a350a3a2538253937291727132927184a032a021a02130a320728580a3a2538253713232a02130a320a25332a0a320a25332a021a0a320a25332a0a32091a4a253a94132a0a320728591a4a253825391729271a94132a02130a3207285a253917232a0213091a4a253825340a182a032a0a250a130 box11986_4_gram7_run0_eq (run_from_eq row11986Orientation.signs 32 16 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a02130a32043104398728580a350a3a2538253937291727132927184a032a021a02130a320728580a3a2538253713232a02130a320a25332a0a320a25332a021a0 box11986_4_gram7_run32_eq (box11986_4_gram7_run64_eq))

private def box11986_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram7_run64 0 0 0 5 (114188592439790) false).map Grid.toRows)
private def box11986_4_gram7_left : Option (Grid 12) := box11986_4_gram7_leftRows.map Grid.ofRows
private theorem box11986_4_gram7_left_eq : splitChild? row11986Orientation.signs box11986_4_gram7_run64 0 0 0 5 (114188592439790) false = box11986_4_gram7_left := by decide +kernel

private def box11986_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram7_run64 0 0 0 5 (114188592439790) true).map Grid.toRows)
private def box11986_4_gram7_right : Option (Grid 12) := box11986_4_gram7_rightRows.map Grid.ofRows
private theorem box11986_4_gram7_right_eq : splitChild? row11986Orientation.signs box11986_4_gram7_run64 0 0 0 5 (114188592439790) true = box11986_4_gram7_right := by decide +kernel

private def box11986_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram7_left.bind (run row11986Orientation.signs 32 0xb972b96297329381b271927132a0b180a34021304310b2967285819491848453a25382539172b962b971b2719271a341403184a043a032a0b180a340a140b130713021304310b0a8b2767285a87581948073a753a25382538153705370a291727132403143a032a0a350a25021505130))).map Grid.toRows)
private def box11986_4_gram8_run0 : Option (Grid 12) := box11986_4_gram8_run0Rows.map Grid.ofRows
private theorem box11986_4_gram8_run0_eq : (box11986_4_gram7_left.bind (run row11986Orientation.signs 32 0xb972b96297329381b271927132a0b180a34021304310b2967285819491848453a25382539172b962b971b2719271a341403184a043a032a0b180a340a140b130713021304310b0a8b2767285a87581948073a753a25382538153705370a291727132403143a032a0a350a25021505130)) = box11986_4_gram8_run0 := by decide +kernel

private def box11986_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram8_run0.bind (run row11986Orientation.signs 24 0xb972b96297329381b271927132a0b180a34021304310b2967285819491848453a25382539172b962b971b2719271a341))).map Grid.toRows)
private def box11986_4_gram8_run32 : Option (Grid 12) := box11986_4_gram8_run32Rows.map Grid.ofRows
private theorem box11986_4_gram8_run32_eq : (box11986_4_gram8_run0.bind (run row11986Orientation.signs 24 0xb972b96297329381b271927132a0b180a34021304310b2967285819491848453a25382539172b962b971b2719271a341)) = box11986_4_gram8_run32 := by decide +kernel

private theorem box11986_4_gram8_run : box11986_4_gram7_left.bind (run row11986Orientation.signs 56 0xb972b96297329381b271927132a0b180a34021304310b2967285819491848453a25382539172b962b971b2719271a341403184a043a032a0b180a340a140b130713021304310b0a8b2767285a87581948073a753a25382538153705370a291727132403143a032a0a350a25021505130) = box11986_4_gram8_run32 :=
  run_from_eq row11986Orientation.signs 32 24 0xb972b96297329381b271927132a0b180a34021304310b2967285819491848453a25382539172b962b971b2719271a341403184a043a032a0b180a340a140b130713021304310b0a8b2767285a87581948073a753a25382538153705370a291727132403143a032a0a350a25021505130 box11986_4_gram8_run0_eq (box11986_4_gram8_run32_eq)

def box11986_4_gram8 : Tree 12 := .close 56 0xb972b96297329381b271927132a0b180a34021304310b2967285819491848453a25382539172b962b971b2719271a341403184a043a032a0b180a340a140b130713021304310b0a8b2767285a87581948073a753a25382538153705370a291727132403143a032a0a350a25021505130
private theorem box11986_4_gram8_checked : box11986_4_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram8_run (by decide +kernel)

private def box11986_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram7_right.bind (run row11986Orientation.signs 13 0x5210219791a4a19450a3a9839372713232a051a0a350a2505130))).map Grid.toRows)
private def box11986_4_gram9_run0 : Option (Grid 12) := box11986_4_gram9_run0Rows.map Grid.ofRows
private theorem box11986_4_gram9_run0_eq : (box11986_4_gram7_right.bind (run row11986Orientation.signs 13 0x5210219791a4a19450a3a9839372713232a051a0a350a2505130)) = box11986_4_gram9_run0 := by decide +kernel

private theorem box11986_4_gram9_run : box11986_4_gram7_right.bind (run row11986Orientation.signs 13 0x5210219791a4a19450a3a9839372713232a051a0a350a2505130) = box11986_4_gram9_run0 :=
  box11986_4_gram9_run0_eq

def box11986_4_gram9 : Tree 12 := .close 13 0x5210219791a4a19450a3a9839372713232a051a0a350a2505130
private theorem box11986_4_gram9_checked : box11986_4_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11986_4_gram9_run (by decide +kernel)

def box11986_4_gram7 : Tree 12 := .split 80 0x4398937284a0403132a0a320431043987285a253825393729271403184a032a02130a32043104398728580a350a3a2538253937291727132927184a032a021a02130a320728580a3a2538253713232a02130a320a25332a0a320a25332a021a0a320a25332a0a32091a4a253a94132a0a320728591a4a253825391729271a94132a02130a3207285a253917232a0213091a4a253825340a182a032a0a250a130 0 5 (114188592439790) box11986_4_gram8 box11986_4_gram9
private theorem box11986_4_gram7_checked : box11986_4_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram7_run box11986_4_gram7_left_eq box11986_4_gram7_right_eq box11986_4_gram8_checked box11986_4_gram9_checked

def box11986_4_gram5 : Tree 12 := .split 4 0x327050a3a0537053 0 10 (20228536430845) box11986_4_gram6 box11986_4_gram7
private theorem box11986_4_gram5_checked : box11986_4_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram5_run box11986_4_gram5_left_eq box11986_4_gram5_right_eq box11986_4_gram6_checked box11986_4_gram7_checked

def box11986_4_gram3 : Tree 12 := .split 0 0x0 0 5 (82841040179717) box11986_4_gram4 box11986_4_gram5
private theorem box11986_4_gram3_checked : box11986_4_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram3_run box11986_4_gram3_left_eq box11986_4_gram3_right_eq box11986_4_gram4_checked box11986_4_gram5_checked

def box11986_4_gram1 : Tree 12 := .split 5 0xa375a753a053a783a320 0 10 (-18358495631003) box11986_4_gram2 box11986_4_gram3
theorem box11986_4_gram1_checked : box11986_4_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_4_gram1_run box11986_4_gram1_left_eq box11986_4_gram1_right_eq box11986_4_gram2_checked box11986_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
