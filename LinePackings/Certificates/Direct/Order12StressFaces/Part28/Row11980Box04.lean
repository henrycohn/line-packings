module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11980_4_start : Option (Grid 12) := box11980_4_startRows.map Grid.ofRows
private theorem box11980_4_start_eq : (some (angleStart row11980Pattern row11980Cuts (205265626766245, 205635062673177))) = box11980_4_start := by decide +kernel

private def box11980_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_4_start.bind (run row11980Orientation.signs 25 0xb3727632703292716130213096b7a7b6a976b2763276b263b372763260323276b263b372763232769275b263763240313270))).map Grid.toRows)
private def box11980_4_gram0_run0 : Option (Grid 12) := box11980_4_gram0_run0Rows.map Grid.ofRows
private theorem box11980_4_gram0_run0_eq : (box11980_4_start.bind (run row11980Orientation.signs 25 0xb3727632703292716130213096b7a7b6a976b2763276b263b372763260323276b263b372763232769275b263763240313270)) = box11980_4_gram0_run0 := by decide +kernel

private theorem box11980_4_gram0_run : box11980_4_start.bind (run row11980Orientation.signs 25 0xb3727632703292716130213096b7a7b6a976b2763276b263b372763260323276b263b372763232769275b263763240313270) = box11980_4_gram0_run0 :=
  box11980_4_gram0_run0_eq

private def box11980_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_4_gram0_run0 0 0 8 11 (-111770001300544) false).map Grid.toRows)
private def box11980_4_gram0_left : Option (Grid 12) := box11980_4_gram0_leftRows.map Grid.ofRows
private theorem box11980_4_gram0_left_eq : splitChild? row11980Orientation.signs box11980_4_gram0_run0 0 0 8 11 (-111770001300544) false = box11980_4_gram0_left := by decide +kernel

private def box11980_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_4_gram0_run0 0 0 8 11 (-111770001300544) true).map Grid.toRows)
private def box11980_4_gram0_right : Option (Grid 12) := box11980_4_gram0_rightRows.map Grid.ofRows
private theorem box11980_4_gram0_right_eq : splitChild? row11980Orientation.signs box11980_4_gram0_run0 0 0 8 11 (-111770001300544) true = box11980_4_gram0_right := by decide +kernel

private def box11980_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_4_gram0_left.bind (run row11980Orientation.signs 27 0x91a49174a18391728172873274802130321074ba84b982b9a3b72197b2869286a7b582b5b58087baa3b8b4a8b3a8a3b782b6b386b083))).map Grid.toRows)
private def box11980_4_gram1_run0 : Option (Grid 12) := box11980_4_gram1_run0Rows.map Grid.ofRows
private theorem box11980_4_gram1_run0_eq : (box11980_4_gram0_left.bind (run row11980Orientation.signs 27 0x91a49174a18391728172873274802130321074ba84b982b9a3b72197b2869286a7b582b5b58087baa3b8b4a8b3a8a3b782b6b386b083)) = box11980_4_gram1_run0 := by decide +kernel

private theorem box11980_4_gram1_run : box11980_4_gram0_left.bind (run row11980Orientation.signs 27 0x91a49174a18391728172873274802130321074ba84b982b9a3b72197b2869286a7b582b5b58087baa3b8b4a8b3a8a3b782b6b386b083) = box11980_4_gram1_run0 :=
  box11980_4_gram1_run0_eq

def box11980_4_gram1 : Tree 12 := .close 27 0x91a49174a18391728172873274802130321074ba84b982b9a3b72197b2869286a7b582b5b58087baa3b8b4a8b3a8a3b782b6b386b083
private theorem box11980_4_gram1_checked : box11980_4_gram1.checkToFrom row11980Orientation.signs (fun _ => false) box11980_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box11980_4_gram1_run (by decide +kernel)

private def box11980_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_4_gram0_right.bind (run row11980Orientation.signs 7 0xa194b592917292b6a97696b8a3b8))).map Grid.toRows)
private def box11980_4_gram2_run0 : Option (Grid 12) := box11980_4_gram2_run0Rows.map Grid.ofRows
private theorem box11980_4_gram2_run0_eq : (box11980_4_gram0_right.bind (run row11980Orientation.signs 7 0xa194b592917292b6a97696b8a3b8)) = box11980_4_gram2_run0 := by decide +kernel

private theorem box11980_4_gram2_run : box11980_4_gram0_right.bind (run row11980Orientation.signs 7 0xa194b592917292b6a97696b8a3b8) = box11980_4_gram2_run0 :=
  box11980_4_gram2_run0_eq

private def box11980_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_4_gram2_run0 0 0 5 11 (-100896840226571) false).map Grid.toRows)
private def box11980_4_gram2_left : Option (Grid 12) := box11980_4_gram2_leftRows.map Grid.ofRows
private theorem box11980_4_gram2_left_eq : splitChild? row11980Orientation.signs box11980_4_gram2_run0 0 0 5 11 (-100896840226571) false = box11980_4_gram2_left := by decide +kernel

private def box11980_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_4_gram2_run0 0 0 5 11 (-100896840226571) true).map Grid.toRows)
private def box11980_4_gram2_right : Option (Grid 12) := box11980_4_gram2_rightRows.map Grid.ofRows
private theorem box11980_4_gram2_right_eq : splitChild? row11980Orientation.signs box11980_4_gram2_run0 0 0 5 11 (-100896840226571) true = box11980_4_gram2_right := by decide +kernel

private def box11980_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_4_gram2_left.bind (run row11980Orientation.signs 32 0x619796b591a465a3a16363729172763276a1a671a3612130321061a8619881a6a1948163917261722130321061a7219792b6a976b2a5a375a19491727632a271a72121303210219792b6b2a5a1949172a271a721219792b6b295a194b592917253b853b792b6b295))).map Grid.toRows)
private def box11980_4_gram3_run0 : Option (Grid 12) := box11980_4_gram3_run0Rows.map Grid.ofRows
private theorem box11980_4_gram3_run0_eq : (box11980_4_gram2_left.bind (run row11980Orientation.signs 32 0x619796b591a465a3a16363729172763276a1a671a3612130321061a8619881a6a1948163917261722130321061a7219792b6a976b2a5a375a19491727632a271a72121303210219792b6b2a5a1949172a271a721219792b6b295a194b592917253b853b792b6b295)) = box11980_4_gram3_run0 := by decide +kernel

private def box11980_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_4_gram3_run0.bind (run row11980Orientation.signs 20 0x619796b591a465a3a16363729172763276a1a671a3612130321061a8619881a6a194816391726172))).map Grid.toRows)
private def box11980_4_gram3_run32 : Option (Grid 12) := box11980_4_gram3_run32Rows.map Grid.ofRows
private theorem box11980_4_gram3_run32_eq : (box11980_4_gram3_run0.bind (run row11980Orientation.signs 20 0x619796b591a465a3a16363729172763276a1a671a3612130321061a8619881a6a194816391726172)) = box11980_4_gram3_run32 := by decide +kernel

private theorem box11980_4_gram3_run : box11980_4_gram2_left.bind (run row11980Orientation.signs 52 0x619796b591a465a3a16363729172763276a1a671a3612130321061a8619881a6a1948163917261722130321061a7219792b6a976b2a5a375a19491727632a271a72121303210219792b6b2a5a1949172a271a721219792b6b295a194b592917253b853b792b6b295) = box11980_4_gram3_run32 :=
  run_from_eq row11980Orientation.signs 32 20 0x619796b591a465a3a16363729172763276a1a671a3612130321061a8619881a6a1948163917261722130321061a7219792b6a976b2a5a375a19491727632a271a72121303210219792b6b2a5a1949172a271a721219792b6b295a194b592917253b853b792b6b295 box11980_4_gram3_run0_eq (box11980_4_gram3_run32_eq)

def box11980_4_gram3 : Tree 12 := .close 52 0x619796b591a465a3a16363729172763276a1a671a3612130321061a8619881a6a1948163917261722130321061a7219792b6a976b2a5a375a19491727632a271a72121303210219792b6b2a5a1949172a271a721219792b6b295a194b592917253b853b792b6b295
private theorem box11980_4_gram3_checked : box11980_4_gram3.checkToFrom row11980Orientation.signs (fun _ => false) box11980_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11980_4_gram3_run (by decide +kernel)

private def box11980_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_4_gram2_right.bind (run row11980Orientation.signs 23 0x7263637276a1a63161a86198a3b761a781a6b376a19476a1a971a371619861a781a6a1946198a975816361a7a7b5))).map Grid.toRows)
private def box11980_4_gram4_run0 : Option (Grid 12) := box11980_4_gram4_run0Rows.map Grid.ofRows
private theorem box11980_4_gram4_run0_eq : (box11980_4_gram2_right.bind (run row11980Orientation.signs 23 0x7263637276a1a63161a86198a3b761a781a6b376a19476a1a971a371619861a781a6a1946198a975816361a7a7b5)) = box11980_4_gram4_run0 := by decide +kernel

private theorem box11980_4_gram4_run : box11980_4_gram2_right.bind (run row11980Orientation.signs 23 0x7263637276a1a63161a86198a3b761a781a6b376a19476a1a971a371619861a781a6a1946198a975816361a7a7b5) = box11980_4_gram4_run0 :=
  box11980_4_gram4_run0_eq

def box11980_4_gram4 : Tree 12 := .close 23 0x7263637276a1a63161a86198a3b761a781a6b376a19476a1a971a371619861a781a6a1946198a975816361a7a7b5
private theorem box11980_4_gram4_checked : box11980_4_gram4.checkToFrom row11980Orientation.signs (fun _ => false) box11980_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box11980_4_gram4_run (by decide +kernel)

def box11980_4_gram2 : Tree 12 := .split 7 0xa194b592917292b6a97696b8a3b8 5 11 (-100896840226571) box11980_4_gram3 box11980_4_gram4
private theorem box11980_4_gram2_checked : box11980_4_gram2.checkToFrom row11980Orientation.signs (fun _ => false) box11980_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11980_4_gram2_run box11980_4_gram2_left_eq box11980_4_gram2_right_eq box11980_4_gram3_checked box11980_4_gram4_checked

def box11980_4_gram0 : Tree 12 := .split 25 0xb3727632703292716130213096b7a7b6a976b2763276b263b372763260323276b263b372763232769275b263763240313270 8 11 (-111770001300544) box11980_4_gram1 box11980_4_gram2
private theorem box11980_4_gram0_checked : box11980_4_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_4_start = true :=
  Tree.checkToFrom_split_eq box11980_4_gram0_run box11980_4_gram0_left_eq box11980_4_gram0_right_eq box11980_4_gram1_checked box11980_4_gram2_checked

def box11980_4 : CoherenceTree 12 := .box box11980_4_gram0

theorem box11980_4_checked : box11980_4.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11980_4_gram0)
    box11980_4_start_eq box11980_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
