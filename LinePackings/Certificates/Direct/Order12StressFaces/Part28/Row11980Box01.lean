module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11980_1_start : Option (Grid 12) := box11980_1_startRows.map Grid.ofRows
private theorem box11980_1_start_eq : (some (angleStart row11980Pattern row11980Cuts (204157319045446, 204526754952379))) = box11980_1_start := by decide +kernel

private def box11980_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_1_start.bind (run row11980Orientation.signs 8 0x3276b263b3729275b263b37276323270))).map Grid.toRows)
private def box11980_1_gram0_run0 : Option (Grid 12) := box11980_1_gram0_run0Rows.map Grid.ofRows
private theorem box11980_1_gram0_run0_eq : (box11980_1_start.bind (run row11980Orientation.signs 8 0x3276b263b3729275b263b37276323270)) = box11980_1_gram0_run0 := by decide +kernel

private theorem box11980_1_gram0_run : box11980_1_start.bind (run row11980Orientation.signs 8 0x3276b263b3729275b263b37276323270) = box11980_1_gram0_run0 :=
  box11980_1_gram0_run0_eq

private def box11980_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_1_gram0_run0 0 0 5 11 (-109603744591010) false).map Grid.toRows)
private def box11980_1_gram0_left : Option (Grid 12) := box11980_1_gram0_leftRows.map Grid.ofRows
private theorem box11980_1_gram0_left_eq : splitChild? row11980Orientation.signs box11980_1_gram0_run0 0 0 5 11 (-109603744591010) false = box11980_1_gram0_left := by decide +kernel

private def box11980_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_1_gram0_run0 0 0 5 11 (-109603744591010) true).map Grid.toRows)
private def box11980_1_gram0_right : Option (Grid 12) := box11980_1_gram0_rightRows.map Grid.ofRows
private theorem box11980_1_gram0_right_eq : splitChild? row11980Orientation.signs box11980_1_gram0_run0 0 0 5 11 (-109603744591010) true = box11980_1_gram0_right := by decide +kernel

private def box11980_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_1_gram0_left.bind (run row11980Orientation.signs 32 0x71baa1b7a7b5b1a4a194a163b592b1726198a3b761a792b681a6b2a5a9758163b372917261727632a371a271a7212130321061a7219792b6b2a5a194a271a721613021303210219792b6a976b295a19491727632603221303210b197219792b6a976b295b5929172763221303210219792b6b295b59221303210219792b6b295b59292b6b27696b592b5b49576322130))).map Grid.toRows)
private def box11980_1_gram1_run0 : Option (Grid 12) := box11980_1_gram1_run0Rows.map Grid.ofRows
private theorem box11980_1_gram1_run0_eq : (box11980_1_gram0_left.bind (run row11980Orientation.signs 32 0x71baa1b7a7b5b1a4a194a163b592b1726198a3b761a792b681a6b2a5a9758163b372917261727632a371a271a7212130321061a7219792b6b2a5a194a271a721613021303210219792b6a976b295a19491727632603221303210b197219792b6a976b295b5929172763221303210219792b6b295b59221303210219792b6b295b59292b6b27696b592b5b49576322130)) = box11980_1_gram1_run0 := by decide +kernel

private def box11980_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_1_gram1_run0.bind (run row11980Orientation.signs 32 0x71baa1b7a7b5b1a4a194a163b592b1726198a3b761a792b681a6b2a5a9758163b372917261727632a371a271a7212130321061a7219792b6b2a5a194a271a721613021303210219792b6a976b295a194))).map Grid.toRows)
private def box11980_1_gram1_run32 : Option (Grid 12) := box11980_1_gram1_run32Rows.map Grid.ofRows
private theorem box11980_1_gram1_run32_eq : (box11980_1_gram1_run0.bind (run row11980Orientation.signs 32 0x71baa1b7a7b5b1a4a194a163b592b1726198a3b761a792b681a6b2a5a9758163b372917261727632a371a271a7212130321061a7219792b6b2a5a194a271a721613021303210219792b6a976b295a194)) = box11980_1_gram1_run32 := by decide +kernel

private def box11980_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_1_gram1_run32.bind (run row11980Orientation.signs 8 0x71baa1b7a7b5b1a4a194a163b592b172))).map Grid.toRows)
private def box11980_1_gram1_run64 : Option (Grid 12) := box11980_1_gram1_run64Rows.map Grid.ofRows
private theorem box11980_1_gram1_run64_eq : (box11980_1_gram1_run32.bind (run row11980Orientation.signs 8 0x71baa1b7a7b5b1a4a194a163b592b172)) = box11980_1_gram1_run64 := by decide +kernel

private theorem box11980_1_gram1_run : box11980_1_gram0_left.bind (run row11980Orientation.signs 72 0x71baa1b7a7b5b1a4a194a163b592b1726198a3b761a792b681a6b2a5a9758163b372917261727632a371a271a7212130321061a7219792b6b2a5a194a271a721613021303210219792b6a976b295a19491727632603221303210b197219792b6a976b295b5929172763221303210219792b6b295b59221303210219792b6b295b59292b6b27696b592b5b49576322130) = box11980_1_gram1_run64 :=
  run_from_eq row11980Orientation.signs 32 40 0x71baa1b7a7b5b1a4a194a163b592b1726198a3b761a792b681a6b2a5a9758163b372917261727632a371a271a7212130321061a7219792b6b2a5a194a271a721613021303210219792b6a976b295a19491727632603221303210b197219792b6a976b295b5929172763221303210219792b6b295b59221303210219792b6b295b59292b6b27696b592b5b49576322130 box11980_1_gram1_run0_eq (run_from_eq row11980Orientation.signs 32 8 0x71baa1b7a7b5b1a4a194a163b592b1726198a3b761a792b681a6b2a5a9758163b372917261727632a371a271a7212130321061a7219792b6b2a5a194a271a721613021303210219792b6a976b295a194 box11980_1_gram1_run32_eq (box11980_1_gram1_run64_eq))

def box11980_1_gram1 : Tree 12 := .close 72 0x71baa1b7a7b5b1a4a194a163b592b1726198a3b761a792b681a6b2a5a9758163b372917261727632a371a271a7212130321061a7219792b6b2a5a194a271a721613021303210219792b6a976b295a19491727632603221303210b197219792b6a976b295b5929172763221303210219792b6b295b59221303210219792b6b295b59292b6b27696b592b5b49576322130
private theorem box11980_1_gram1_checked : box11980_1_gram1.checkToFrom row11980Orientation.signs (fun _ => false) box11980_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box11980_1_gram1_run (by decide +kernel)

private def box11980_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_1_gram0_right.bind (run row11980Orientation.signs 13 0x9271613021303276a975917276326032213096b792b6b276a7b5))).map Grid.toRows)
private def box11980_1_gram2_run0 : Option (Grid 12) := box11980_1_gram2_run0Rows.map Grid.ofRows
private theorem box11980_1_gram2_run0_eq : (box11980_1_gram0_right.bind (run row11980Orientation.signs 13 0x9271613021303276a975917276326032213096b792b6b276a7b5)) = box11980_1_gram2_run0 := by decide +kernel

private theorem box11980_1_gram2_run : box11980_1_gram0_right.bind (run row11980Orientation.signs 13 0x9271613021303276a975917276326032213096b792b6b276a7b5) = box11980_1_gram2_run0 :=
  box11980_1_gram2_run0_eq

private def box11980_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_1_gram2_run0 0 0 8 11 (-109603744591010) false).map Grid.toRows)
private def box11980_1_gram2_left : Option (Grid 12) := box11980_1_gram2_leftRows.map Grid.ofRows
private theorem box11980_1_gram2_left_eq : splitChild? row11980Orientation.signs box11980_1_gram2_run0 0 0 8 11 (-109603744591010) false = box11980_1_gram2_left := by decide +kernel

private def box11980_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_1_gram2_run0 0 0 8 11 (-109603744591010) true).map Grid.toRows)
private def box11980_1_gram2_right : Option (Grid 12) := box11980_1_gram2_rightRows.map Grid.ofRows
private theorem box11980_1_gram2_right_eq : splitChild? row11980Orientation.signs box11980_1_gram2_run0 0 0 8 11 (-109603744591010) true = box11980_1_gram2_right := by decide +kernel

private def box11980_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_1_gram2_left.bind (run row11980Orientation.signs 32 0x2197928672a591a4a18396728172965287327632a27192712130321082b9a3b7219792b6b286a28696b5a1946582917287ba82b9a3b8b3a8a3b792b682b6b386b28682b5))).map Grid.toRows)
private def box11980_1_gram3_run0 : Option (Grid 12) := box11980_1_gram3_run0Rows.map Grid.ofRows
private theorem box11980_1_gram3_run0_eq : (box11980_1_gram2_left.bind (run row11980Orientation.signs 32 0x2197928672a591a4a18396728172965287327632a27192712130321082b9a3b7219792b6b286a28696b5a1946582917287ba82b9a3b8b3a8a3b792b682b6b386b28682b5)) = box11980_1_gram3_run0 := by decide +kernel

private def box11980_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_1_gram3_run0.bind (run row11980Orientation.signs 2 0x21979286))).map Grid.toRows)
private def box11980_1_gram3_run32 : Option (Grid 12) := box11980_1_gram3_run32Rows.map Grid.ofRows
private theorem box11980_1_gram3_run32_eq : (box11980_1_gram3_run0.bind (run row11980Orientation.signs 2 0x21979286)) = box11980_1_gram3_run32 := by decide +kernel

private theorem box11980_1_gram3_run : box11980_1_gram2_left.bind (run row11980Orientation.signs 34 0x2197928672a591a4a18396728172965287327632a27192712130321082b9a3b7219792b6b286a28696b5a1946582917287ba82b9a3b8b3a8a3b792b682b6b386b28682b5) = box11980_1_gram3_run32 :=
  run_from_eq row11980Orientation.signs 32 2 0x2197928672a591a4a18396728172965287327632a27192712130321082b9a3b7219792b6b286a28696b5a1946582917287ba82b9a3b8b3a8a3b792b682b6b386b28682b5 box11980_1_gram3_run0_eq (box11980_1_gram3_run32_eq)

def box11980_1_gram3 : Tree 12 := .close 34 0x2197928672a591a4a18396728172965287327632a27192712130321082b9a3b7219792b6b286a28696b5a1946582917287ba82b9a3b8b3a8a3b792b682b6b386b28682b5
private theorem box11980_1_gram3_checked : box11980_1_gram3.checkToFrom row11980Orientation.signs (fun _ => false) box11980_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11980_1_gram3_run (by decide +kernel)

private def box11980_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_1_gram2_right.bind (run row11980Orientation.signs 20 0x736276a161a8619881a691a4a194617276a1a97161a72197a1948163a97161a7a194917292b696b8))).map Grid.toRows)
private def box11980_1_gram4_run0 : Option (Grid 12) := box11980_1_gram4_run0Rows.map Grid.ofRows
private theorem box11980_1_gram4_run0_eq : (box11980_1_gram2_right.bind (run row11980Orientation.signs 20 0x736276a161a8619881a691a4a194617276a1a97161a72197a1948163a97161a7a194917292b696b8)) = box11980_1_gram4_run0 := by decide +kernel

private theorem box11980_1_gram4_run : box11980_1_gram2_right.bind (run row11980Orientation.signs 20 0x736276a161a8619881a691a4a194617276a1a97161a72197a1948163a97161a7a194917292b696b8) = box11980_1_gram4_run0 :=
  box11980_1_gram4_run0_eq

def box11980_1_gram4 : Tree 12 := .close 20 0x736276a161a8619881a691a4a194617276a1a97161a72197a1948163a97161a7a194917292b696b8
private theorem box11980_1_gram4_checked : box11980_1_gram4.checkToFrom row11980Orientation.signs (fun _ => false) box11980_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box11980_1_gram4_run (by decide +kernel)

def box11980_1_gram2 : Tree 12 := .split 13 0x9271613021303276a975917276326032213096b792b6b276a7b5 8 11 (-109603744591010) box11980_1_gram3 box11980_1_gram4
private theorem box11980_1_gram2_checked : box11980_1_gram2.checkToFrom row11980Orientation.signs (fun _ => false) box11980_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11980_1_gram2_run box11980_1_gram2_left_eq box11980_1_gram2_right_eq box11980_1_gram3_checked box11980_1_gram4_checked

def box11980_1_gram0 : Tree 12 := .split 8 0x3276b263b3729275b263b37276323270 5 11 (-109603744591010) box11980_1_gram1 box11980_1_gram2
private theorem box11980_1_gram0_checked : box11980_1_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_1_start = true :=
  Tree.checkToFrom_split_eq box11980_1_gram0_run box11980_1_gram0_left_eq box11980_1_gram0_right_eq box11980_1_gram1_checked box11980_1_gram2_checked

def box11980_1 : CoherenceTree 12 := .box box11980_1_gram0

theorem box11980_1_checked : box11980_1.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11980_1_gram0)
    box11980_1_start_eq box11980_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
