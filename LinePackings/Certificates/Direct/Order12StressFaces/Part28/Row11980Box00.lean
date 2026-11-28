module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11980_0_start : Option (Grid 12) := box11980_0_startRows.map Grid.ofRows
private theorem box11980_0_start_eq : (some (angleStart row11980Pattern row11980Cuts (203787883138514, 204157319045446))) = box11980_0_start := by decide +kernel

private def box11980_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_start.bind (run row11980Orientation.signs 7 0xb263b372b263b3729275b2633270))).map Grid.toRows)
private def box11980_0_gram0_run0 : Option (Grid 12) := box11980_0_gram0_run0Rows.map Grid.ofRows
private theorem box11980_0_gram0_run0_eq : (box11980_0_start.bind (run row11980Orientation.signs 7 0xb263b372b263b3729275b2633270)) = box11980_0_gram0_run0 := by decide +kernel

private theorem box11980_0_gram0_run : box11980_0_start.bind (run row11980Orientation.signs 7 0xb263b372b263b3729275b2633270) = box11980_0_gram0_run0 :=
  box11980_0_gram0_run0_eq

private def box11980_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_0_gram0_run0 0 0 5 11 (-108883598559678) false).map Grid.toRows)
private def box11980_0_gram0_left : Option (Grid 12) := box11980_0_gram0_leftRows.map Grid.ofRows
private theorem box11980_0_gram0_left_eq : splitChild? row11980Orientation.signs box11980_0_gram0_run0 0 0 5 11 (-108883598559678) false = box11980_0_gram0_left := by decide +kernel

private def box11980_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_0_gram0_run0 0 0 5 11 (-108883598559678) true).map Grid.toRows)
private def box11980_0_gram0_right : Option (Grid 12) := box11980_0_gram0_rightRows.map Grid.ofRows
private theorem box11980_0_gram0_right_eq : splitChild? row11980Orientation.signs box11980_0_gram0_run0 0 0 5 11 (-108883598559678) true = box11980_0_gram0_right := by decide +kernel

private def box11980_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_gram0_left.bind (run row11980Orientation.signs 13 0x21303210219792b6b29553b792b6a986b27696b5b8a5b4952130))).map Grid.toRows)
private def box11980_0_gram1_run0 : Option (Grid 12) := box11980_0_gram1_run0Rows.map Grid.ofRows
private theorem box11980_0_gram1_run0_eq : (box11980_0_gram0_left.bind (run row11980Orientation.signs 13 0x21303210219792b6b29553b792b6a986b27696b5b8a5b4952130)) = box11980_0_gram1_run0 := by decide +kernel

private theorem box11980_0_gram1_run : box11980_0_gram0_left.bind (run row11980Orientation.signs 13 0x21303210219792b6b29553b792b6a986b27696b5b8a5b4952130) = box11980_0_gram1_run0 :=
  box11980_0_gram1_run0_eq

private def box11980_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_0_gram1_run0 0 0 8 11 (-82219221017799) false).map Grid.toRows)
private def box11980_0_gram1_left : Option (Grid 12) := box11980_0_gram1_leftRows.map Grid.ofRows
private theorem box11980_0_gram1_left_eq : splitChild? row11980Orientation.signs box11980_0_gram1_run0 0 0 8 11 (-82219221017799) false = box11980_0_gram1_left := by decide +kernel

private def box11980_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_0_gram1_run0 0 0 8 11 (-82219221017799) true).map Grid.toRows)
private def box11980_0_gram1_right : Option (Grid 12) := box11980_0_gram1_rightRows.map Grid.ofRows
private theorem box11980_0_gram1_right_eq : splitChild? row11980Orientation.signs box11980_0_gram1_run0 0 0 8 11 (-82219221017799) true = box11980_0_gram1_right := by decide +kernel

private def box11980_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_gram1_left.bind (run row11980Orientation.signs 28 0x915451b3b58351b2b192b3829172b132513292712130321054ba53b8b5a8b197219792b682b6b286928682b5b385b1a4a194917221303210))).map Grid.toRows)
private def box11980_0_gram2_run0 : Option (Grid 12) := box11980_0_gram2_run0Rows.map Grid.ofRows
private theorem box11980_0_gram2_run0_eq : (box11980_0_gram1_left.bind (run row11980Orientation.signs 28 0x915451b3b58351b2b192b3829172b132513292712130321054ba53b8b5a8b197219792b682b6b286928682b5b385b1a4a194917221303210)) = box11980_0_gram2_run0 := by decide +kernel

private theorem box11980_0_gram2_run : box11980_0_gram1_left.bind (run row11980Orientation.signs 28 0x915451b3b58351b2b192b3829172b132513292712130321054ba53b8b5a8b197219792b682b6b286928682b5b385b1a4a194917221303210) = box11980_0_gram2_run0 :=
  box11980_0_gram2_run0_eq

def box11980_0_gram2 : Tree 12 := .close 28 0x915451b3b58351b2b192b3829172b132513292712130321054ba53b8b5a8b197219792b682b6b286928682b5b385b1a4a194917221303210
private theorem box11980_0_gram2_checked : box11980_0_gram2.checkToFrom row11980Orientation.signs (fun _ => false) box11980_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box11980_0_gram2_run (by decide +kernel)

private def box11980_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_gram1_right.bind (run row11980Orientation.signs 32 0x917591a45183a163816361536152a971a3715371a72121305120321051ba53b761a7b1972197928682b5a375b1a451a4a194b592917276329271a7216130213032102197a98692868265a194917260322130321054ba65b996b853b8219792b6b295))).map Grid.toRows)
private def box11980_0_gram3_run0 : Option (Grid 12) := box11980_0_gram3_run0Rows.map Grid.ofRows
private theorem box11980_0_gram3_run0_eq : (box11980_0_gram1_right.bind (run row11980Orientation.signs 32 0x917591a45183a163816361536152a971a3715371a72121305120321051ba53b761a7b1972197928682b5a375b1a451a4a194b592917276329271a7216130213032102197a98692868265a194917260322130321054ba65b996b853b8219792b6b295)) = box11980_0_gram3_run0 := by decide +kernel

private def box11980_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_gram3_run0.bind (run row11980Orientation.signs 17 0x917591a45183a163816361536152a971a3715371a72121305120321051ba53b761a7))).map Grid.toRows)
private def box11980_0_gram3_run32 : Option (Grid 12) := box11980_0_gram3_run32Rows.map Grid.ofRows
private theorem box11980_0_gram3_run32_eq : (box11980_0_gram3_run0.bind (run row11980Orientation.signs 17 0x917591a45183a163816361536152a971a3715371a72121305120321051ba53b761a7)) = box11980_0_gram3_run32 := by decide +kernel

private theorem box11980_0_gram3_run : box11980_0_gram1_right.bind (run row11980Orientation.signs 49 0x917591a45183a163816361536152a971a3715371a72121305120321051ba53b761a7b1972197928682b5a375b1a451a4a194b592917276329271a7216130213032102197a98692868265a194917260322130321054ba65b996b853b8219792b6b295) = box11980_0_gram3_run32 :=
  run_from_eq row11980Orientation.signs 32 17 0x917591a45183a163816361536152a971a3715371a72121305120321051ba53b761a7b1972197928682b5a375b1a451a4a194b592917276329271a7216130213032102197a98692868265a194917260322130321054ba65b996b853b8219792b6b295 box11980_0_gram3_run0_eq (box11980_0_gram3_run32_eq)

def box11980_0_gram3 : Tree 12 := .close 49 0x917591a45183a163816361536152a971a3715371a72121305120321051ba53b761a7b1972197928682b5a375b1a451a4a194b592917276329271a7216130213032102197a98692868265a194917260322130321054ba65b996b853b8219792b6b295
private theorem box11980_0_gram3_checked : box11980_0_gram3.checkToFrom row11980Orientation.signs (fun _ => false) box11980_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11980_0_gram3_run (by decide +kernel)

def box11980_0_gram1 : Tree 12 := .split 13 0x21303210219792b6b29553b792b6a986b27696b5b8a5b4952130 8 11 (-82219221017799) box11980_0_gram2 box11980_0_gram3
private theorem box11980_0_gram1_checked : box11980_0_gram1.checkToFrom row11980Orientation.signs (fun _ => false) box11980_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11980_0_gram1_run box11980_0_gram1_left_eq box11980_0_gram1_right_eq box11980_0_gram2_checked box11980_0_gram3_checked

private def box11980_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_gram0_right.bind (run row11980Orientation.signs 18 0x927161302130b276327691727632213096a892b63276a9757632b2763276a7b576326032))).map Grid.toRows)
private def box11980_0_gram4_run0 : Option (Grid 12) := box11980_0_gram4_run0Rows.map Grid.ofRows
private theorem box11980_0_gram4_run0_eq : (box11980_0_gram0_right.bind (run row11980Orientation.signs 18 0x927161302130b276327691727632213096a892b63276a9757632b2763276a7b576326032)) = box11980_0_gram4_run0 := by decide +kernel

private theorem box11980_0_gram4_run : box11980_0_gram0_right.bind (run row11980Orientation.signs 18 0x927161302130b276327691727632213096a892b63276a9757632b2763276a7b576326032) = box11980_0_gram4_run0 :=
  box11980_0_gram4_run0_eq

private def box11980_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_0_gram4_run0 0 0 8 11 (-108883598559678) false).map Grid.toRows)
private def box11980_0_gram4_left : Option (Grid 12) := box11980_0_gram4_leftRows.map Grid.ofRows
private theorem box11980_0_gram4_left_eq : splitChild? row11980Orientation.signs box11980_0_gram4_run0 0 0 8 11 (-108883598559678) false = box11980_0_gram4_left := by decide +kernel

private def box11980_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_0_gram4_run0 0 0 8 11 (-108883598559678) true).map Grid.toRows)
private def box11980_0_gram4_right : Option (Grid 12) := box11980_0_gram4_rightRows.map Grid.ofRows
private theorem box11980_0_gram4_right_eq : splitChild? row11980Orientation.signs box11980_0_gram4_run0 0 0 8 11 (-108883598559678) true = box11980_0_gram4_right := by decide +kernel

private def box11980_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_gram4_left.bind (run row11980Orientation.signs 15 0xb298b286b86292712130321082b9219792b6b28682b992b682b6b28682b5))).map Grid.toRows)
private def box11980_0_gram5_run0 : Option (Grid 12) := box11980_0_gram5_run0Rows.map Grid.ofRows
private theorem box11980_0_gram5_run0_eq : (box11980_0_gram4_left.bind (run row11980Orientation.signs 15 0xb298b286b86292712130321082b9219792b6b28682b992b682b6b28682b5)) = box11980_0_gram5_run0 := by decide +kernel

private theorem box11980_0_gram5_run : box11980_0_gram4_left.bind (run row11980Orientation.signs 15 0xb298b286b86292712130321082b9219792b6b28682b992b682b6b28682b5) = box11980_0_gram5_run0 :=
  box11980_0_gram5_run0_eq

def box11980_0_gram5 : Tree 12 := .close 15 0xb298b286b86292712130321082b9219792b6b28682b992b682b6b28682b5
private theorem box11980_0_gram5_checked : box11980_0_gram5.checkToFrom row11980Orientation.signs (fun _ => false) box11980_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11980_0_gram5_run (by decide +kernel)

private def box11980_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_gram4_right.bind (run row11980Orientation.signs 32 0xa63161a86198a3b761a781a6b376a194763276a1321061a7219792b6b2a691a4a19481636172763276a1a971a371a2712130321061a7219792b6b276a19491726172763221303210219792b696b8))).map Grid.toRows)
private def box11980_0_gram6_run0 : Option (Grid 12) := box11980_0_gram6_run0Rows.map Grid.ofRows
private theorem box11980_0_gram6_run0_eq : (box11980_0_gram4_right.bind (run row11980Orientation.signs 32 0xa63161a86198a3b761a781a6b376a194763276a1321061a7219792b6b2a691a4a19481636172763276a1a971a371a2712130321061a7219792b6b276a19491726172763221303210219792b696b8)) = box11980_0_gram6_run0 := by decide +kernel

private def box11980_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_0_gram6_run0.bind (run row11980Orientation.signs 7 0xa63161a86198a3b761a781a6b376))).map Grid.toRows)
private def box11980_0_gram6_run32 : Option (Grid 12) := box11980_0_gram6_run32Rows.map Grid.ofRows
private theorem box11980_0_gram6_run32_eq : (box11980_0_gram6_run0.bind (run row11980Orientation.signs 7 0xa63161a86198a3b761a781a6b376)) = box11980_0_gram6_run32 := by decide +kernel

private theorem box11980_0_gram6_run : box11980_0_gram4_right.bind (run row11980Orientation.signs 39 0xa63161a86198a3b761a781a6b376a194763276a1321061a7219792b6b2a691a4a19481636172763276a1a971a371a2712130321061a7219792b6b276a19491726172763221303210219792b696b8) = box11980_0_gram6_run32 :=
  run_from_eq row11980Orientation.signs 32 7 0xa63161a86198a3b761a781a6b376a194763276a1321061a7219792b6b2a691a4a19481636172763276a1a971a371a2712130321061a7219792b6b276a19491726172763221303210219792b696b8 box11980_0_gram6_run0_eq (box11980_0_gram6_run32_eq)

def box11980_0_gram6 : Tree 12 := .close 39 0xa63161a86198a3b761a781a6b376a194763276a1321061a7219792b6b2a691a4a19481636172763276a1a971a371a2712130321061a7219792b6b276a19491726172763221303210219792b696b8
private theorem box11980_0_gram6_checked : box11980_0_gram6.checkToFrom row11980Orientation.signs (fun _ => false) box11980_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11980_0_gram6_run (by decide +kernel)

def box11980_0_gram4 : Tree 12 := .split 18 0x927161302130b276327691727632213096a892b63276a9757632b2763276a7b576326032 8 11 (-108883598559678) box11980_0_gram5 box11980_0_gram6
private theorem box11980_0_gram4_checked : box11980_0_gram4.checkToFrom row11980Orientation.signs (fun _ => false) box11980_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11980_0_gram4_run box11980_0_gram4_left_eq box11980_0_gram4_right_eq box11980_0_gram5_checked box11980_0_gram6_checked

def box11980_0_gram0 : Tree 12 := .split 7 0xb263b372b263b3729275b2633270 5 11 (-108883598559678) box11980_0_gram1 box11980_0_gram4
private theorem box11980_0_gram0_checked : box11980_0_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_0_start = true :=
  Tree.checkToFrom_split_eq box11980_0_gram0_run box11980_0_gram0_left_eq box11980_0_gram0_right_eq box11980_0_gram1_checked box11980_0_gram4_checked

def box11980_0 : CoherenceTree 12 := .box box11980_0_gram0

theorem box11980_0_checked : box11980_0.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11980_0_gram0)
    box11980_0_start_eq box11980_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
