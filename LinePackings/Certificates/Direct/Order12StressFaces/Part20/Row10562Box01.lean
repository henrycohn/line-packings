module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box10562_1_start : Option (Grid 12) := box10562_1_startRows.map Grid.ofRows
private theorem box10562_1_start_eq : (some (angleStart row10562Pattern row10562Cuts (204157319045446, 204526754952379))) = box10562_1_start := by decide +kernel

private def box10562_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_start.bind (run row10562Orientation.signs 13 0x213085b6603240314380326065b885b6603265b885b6a0836582))).map Grid.toRows)
private def box10562_1_gram0_run0 : Option (Grid 12) := box10562_1_gram0_run0Rows.map Grid.ofRows
private theorem box10562_1_gram0_run0_eq : (box10562_1_start.bind (run row10562Orientation.signs 13 0x213085b6603240314380326065b885b6603265b885b6a0836582)) = box10562_1_gram0_run0 := by decide +kernel

private theorem box10562_1_gram0_run : box10562_1_start.bind (run row10562Orientation.signs 13 0x213085b6603240314380326065b885b6603265b885b6a0836582) = box10562_1_gram0_run0 :=
  box10562_1_gram0_run0_eq

private def box10562_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_1_gram0_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box10562_1_gram0_left : Option (Grid 12) := box10562_1_gram0_leftRows.map Grid.ofRows
private theorem box10562_1_gram0_left_eq : splitChild? row10562Orientation.signs box10562_1_gram0_run0 0 0 4 7 (-109603744591010) false = box10562_1_gram0_left := by decide +kernel

private def box10562_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_1_gram0_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box10562_1_gram0_right : Option (Grid 12) := box10562_1_gram0_rightRows.map Grid.ofRows
private theorem box10562_1_gram0_right_eq : splitChild? row10562Orientation.signs box10562_1_gram0_run0 0 0 4 7 (-109603744591010) true = box10562_1_gram0_right := by decide +kernel

private def box10562_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_gram0_left.bind (run row10562Orientation.signs 19 0x438065b885b640314380431040314380431040314380431040314380431065b8648740314380))).map Grid.toRows)
private def box10562_1_gram1_run0 : Option (Grid 12) := box10562_1_gram1_run0Rows.map Grid.ofRows
private theorem box10562_1_gram1_run0_eq : (box10562_1_gram0_left.bind (run row10562Orientation.signs 19 0x438065b885b640314380431040314380431040314380431040314380431065b8648740314380)) = box10562_1_gram1_run0 := by decide +kernel

private theorem box10562_1_gram1_run : box10562_1_gram0_left.bind (run row10562Orientation.signs 19 0x438065b885b640314380431040314380431040314380431040314380431065b8648740314380) = box10562_1_gram1_run0 :=
  box10562_1_gram1_run0_eq

private def box10562_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_1_gram1_run0 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10562_1_gram1_left : Option (Grid 12) := box10562_1_gram1_leftRows.map Grid.ofRows
private theorem box10562_1_gram1_left_eq : splitChild? row10562Orientation.signs box10562_1_gram1_run0 0 0 3 4 (88418218383896) false = box10562_1_gram1_left := by decide +kernel

private def box10562_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_1_gram1_run0 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10562_1_gram1_right : Option (Grid 12) := box10562_1_gram1_rightRows.map Grid.ofRows
private theorem box10562_1_gram1_right_eq : splitChild? row10562Orientation.signs box10562_1_gram1_run0 0 0 3 4 (88418218383896) true = box10562_1_gram1_right := by decide +kernel

private def box10562_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_gram1_left.bind (run row10562Orientation.signs 12 0x312021833210218321303210218381433260608464834031))).map Grid.toRows)
private def box10562_1_gram2_run0 : Option (Grid 12) := box10562_1_gram2_run0Rows.map Grid.ofRows
private theorem box10562_1_gram2_run0_eq : (box10562_1_gram1_left.bind (run row10562Orientation.signs 12 0x312021833210218321303210218381433260608464834031)) = box10562_1_gram2_run0 := by decide +kernel

private theorem box10562_1_gram2_run : box10562_1_gram1_left.bind (run row10562Orientation.signs 12 0x312021833210218321303210218381433260608464834031) = box10562_1_gram2_run0 :=
  box10562_1_gram2_run0_eq

def box10562_1_gram2 : Tree 12 := .close 12 0x312021833210218321303210218381433260608464834031
private theorem box10562_1_gram2_checked : box10562_1_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box10562_1_gram2_run (by decide +kernel)

private def box10562_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_gram1_right.bind (run row10562Orientation.signs 20 0x4082804242314031326042502130431042108043604350825062603240313260431085b660844031))).map Grid.toRows)
private def box10562_1_gram3_run0 : Option (Grid 12) := box10562_1_gram3_run0Rows.map Grid.ofRows
private theorem box10562_1_gram3_run0_eq : (box10562_1_gram1_right.bind (run row10562Orientation.signs 20 0x4082804242314031326042502130431042108043604350825062603240313260431085b660844031)) = box10562_1_gram3_run0 := by decide +kernel

private theorem box10562_1_gram3_run : box10562_1_gram1_right.bind (run row10562Orientation.signs 20 0x4082804242314031326042502130431042108043604350825062603240313260431085b660844031) = box10562_1_gram3_run0 :=
  box10562_1_gram3_run0_eq

def box10562_1_gram3 : Tree 12 := .close 20 0x4082804242314031326042502130431042108043604350825062603240313260431085b660844031
private theorem box10562_1_gram3_checked : box10562_1_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_1_gram3_run (by decide +kernel)

def box10562_1_gram1 : Tree 12 := .split 19 0x438065b885b640314380431040314380431040314380431040314380431065b8648740314380 3 4 (88418218383896) box10562_1_gram2 box10562_1_gram3
private theorem box10562_1_gram1_checked : box10562_1_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_1_gram1_run box10562_1_gram1_left_eq box10562_1_gram1_right_eq box10562_1_gram2_checked box10562_1_gram3_checked

private def box10562_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_gram0_right.bind (run row10562Orientation.signs 32 0x42a5a14021303210438021502130321051a4a082548021502130321051a45082403154804380215021304310321085bab0a5ba85a28551a4508240315480438021502130431085baba8551a45082403154804380431085baba855082403143803260431085ba60a8403143804310b2a5ba8540314380a280431050a2a08240314380431085baa6b8ba85a285a04140314380431085bab3a8a197a2b5ba85ba94a974403143804310))).map Grid.toRows)
private def box10562_1_gram4_run0 : Option (Grid 12) := box10562_1_gram4_run0Rows.map Grid.ofRows
private theorem box10562_1_gram4_run0_eq : (box10562_1_gram0_right.bind (run row10562Orientation.signs 32 0x42a5a14021303210438021502130321051a4a082548021502130321051a45082403154804380215021304310321085bab0a5ba85a28551a4508240315480438021502130431085baba8551a45082403154804380431085baba855082403143803260431085ba60a8403143804310b2a5ba8540314380a280431050a2a08240314380431085baa6b8ba85a285a04140314380431085bab3a8a197a2b5ba85ba94a974403143804310)) = box10562_1_gram4_run0 := by decide +kernel

private def box10562_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_gram4_run0.bind (run row10562Orientation.signs 32 0x42a5a14021303210438021502130321051a4a082548021502130321051a45082403154804380215021304310321085bab0a5ba85a28551a4508240315480438021502130431085baba8551a45082403154804380431085baba855082403143803260431085ba60a8))).map Grid.toRows)
private def box10562_1_gram4_run32 : Option (Grid 12) := box10562_1_gram4_run32Rows.map Grid.ofRows
private theorem box10562_1_gram4_run32_eq : (box10562_1_gram4_run0.bind (run row10562Orientation.signs 32 0x42a5a14021303210438021502130321051a4a082548021502130321051a45082403154804380215021304310321085bab0a5ba85a28551a4508240315480438021502130431085baba8551a45082403154804380431085baba855082403143803260431085ba60a8)) = box10562_1_gram4_run32 := by decide +kernel

private def box10562_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_gram4_run32.bind (run row10562Orientation.signs 20 0x42a5a14021303210438021502130321051a4a082548021502130321051a450824031548043802150))).map Grid.toRows)
private def box10562_1_gram4_run64 : Option (Grid 12) := box10562_1_gram4_run64Rows.map Grid.ofRows
private theorem box10562_1_gram4_run64_eq : (box10562_1_gram4_run32.bind (run row10562Orientation.signs 20 0x42a5a14021303210438021502130321051a4a082548021502130321051a450824031548043802150)) = box10562_1_gram4_run64 := by decide +kernel

private theorem box10562_1_gram4_run : box10562_1_gram0_right.bind (run row10562Orientation.signs 84 0x42a5a14021303210438021502130321051a4a082548021502130321051a45082403154804380215021304310321085bab0a5ba85a28551a4508240315480438021502130431085baba8551a45082403154804380431085baba855082403143803260431085ba60a8403143804310b2a5ba8540314380a280431050a2a08240314380431085baa6b8ba85a285a04140314380431085bab3a8a197a2b5ba85ba94a974403143804310) = box10562_1_gram4_run64 :=
  run_from_eq row10562Orientation.signs 32 52 0x42a5a14021303210438021502130321051a4a082548021502130321051a45082403154804380215021304310321085bab0a5ba85a28551a4508240315480438021502130431085baba8551a45082403154804380431085baba855082403143803260431085ba60a8403143804310b2a5ba8540314380a280431050a2a08240314380431085baa6b8ba85a285a04140314380431085bab3a8a197a2b5ba85ba94a974403143804310 box10562_1_gram4_run0_eq (run_from_eq row10562Orientation.signs 32 20 0x42a5a14021303210438021502130321051a4a082548021502130321051a45082403154804380215021304310321085bab0a5ba85a28551a4508240315480438021502130431085baba8551a45082403154804380431085baba855082403143803260431085ba60a8 box10562_1_gram4_run32_eq (box10562_1_gram4_run64_eq))

private def box10562_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_1_gram4_run64 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10562_1_gram4_left : Option (Grid 12) := box10562_1_gram4_leftRows.map Grid.ofRows
private theorem box10562_1_gram4_left_eq : splitChild? row10562Orientation.signs box10562_1_gram4_run64 0 0 3 4 (88418218383896) false = box10562_1_gram4_left := by decide +kernel

private def box10562_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_1_gram4_run64 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10562_1_gram4_right : Option (Grid 12) := box10562_1_gram4_rightRows.map Grid.ofRows
private theorem box10562_1_gram4_right_eq : splitChild? row10562Orientation.signs box10562_1_gram4_run64 0 0 3 4 (88418218383896) true = box10562_1_gram4_right := by decide +kernel

private def box10562_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_gram4_left.bind (run row10562Orientation.signs 21 0x4231428082302130321082b642a5b28321838043403154804380b3402130321021838143403121303210))).map Grid.toRows)
private def box10562_1_gram5_run0 : Option (Grid 12) := box10562_1_gram5_run0Rows.map Grid.ofRows
private theorem box10562_1_gram5_run0_eq : (box10562_1_gram4_left.bind (run row10562Orientation.signs 21 0x4231428082302130321082b642a5b28321838043403154804380b3402130321021838143403121303210)) = box10562_1_gram5_run0 := by decide +kernel

private theorem box10562_1_gram5_run : box10562_1_gram4_left.bind (run row10562Orientation.signs 21 0x4231428082302130321082b642a5b28321838043403154804380b3402130321021838143403121303210) = box10562_1_gram5_run0 :=
  box10562_1_gram5_run0_eq

def box10562_1_gram5 : Tree 12 := .close 21 0x4231428082302130321082b642a5b28321838043403154804380b3402130321021838143403121303210
private theorem box10562_1_gram5_checked : box10562_1_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_1_gram5_run (by decide +kernel)

private def box10562_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_1_gram4_right.bind (run row10562Orientation.signs 10 0x804242314031213043104210321021a881434031))).map Grid.toRows)
private def box10562_1_gram6_run0 : Option (Grid 12) := box10562_1_gram6_run0Rows.map Grid.ofRows
private theorem box10562_1_gram6_run0_eq : (box10562_1_gram4_right.bind (run row10562Orientation.signs 10 0x804242314031213043104210321021a881434031)) = box10562_1_gram6_run0 := by decide +kernel

private theorem box10562_1_gram6_run : box10562_1_gram4_right.bind (run row10562Orientation.signs 10 0x804242314031213043104210321021a881434031) = box10562_1_gram6_run0 :=
  box10562_1_gram6_run0_eq

def box10562_1_gram6 : Tree 12 := .close 10 0x804242314031213043104210321021a881434031
private theorem box10562_1_gram6_checked : box10562_1_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_1_gram6_run (by decide +kernel)

def box10562_1_gram4 : Tree 12 := .split 84 0x42a5a14021303210438021502130321051a4a082548021502130321051a45082403154804380215021304310321085bab0a5ba85a28551a4508240315480438021502130431085baba8551a45082403154804380431085baba855082403143803260431085ba60a8403143804310b2a5ba8540314380a280431050a2a08240314380431085baa6b8ba85a285a04140314380431085bab3a8a197a2b5ba85ba94a974403143804310 3 4 (88418218383896) box10562_1_gram5 box10562_1_gram6
private theorem box10562_1_gram4_checked : box10562_1_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_1_gram4_run box10562_1_gram4_left_eq box10562_1_gram4_right_eq box10562_1_gram5_checked box10562_1_gram6_checked

def box10562_1_gram0 : Tree 12 := .split 13 0x213085b6603240314380326065b885b6603265b885b6a0836582 4 7 (-109603744591010) box10562_1_gram1 box10562_1_gram4
private theorem box10562_1_gram0_checked : box10562_1_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_1_start = true :=
  Tree.checkToFrom_split_eq box10562_1_gram0_run box10562_1_gram0_left_eq box10562_1_gram0_right_eq box10562_1_gram1_checked box10562_1_gram4_checked

def box10562_1 : CoherenceTree 12 := .box box10562_1_gram0

theorem box10562_1_checked : box10562_1.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box10562_1_gram0)
    box10562_1_start_eq box10562_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
