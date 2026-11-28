module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27645 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27645_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27645Pattern row27645Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box27645_2_start : Option (Grid 12) := box27645_2_startRows.map Grid.ofRows
private theorem box27645_2_start_eq : (some (angleStart row27645Pattern row27645Cuts (206743370393976, 207482242207841))) = box27645_2_start := by decide +kernel

private def box27645_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_start.bind (run row27645Orientation.signs 5 0xa092a0722160a2977092))).map Grid.toRows)
private def box27645_2_gram0_run0 : Option (Grid 12) := box27645_2_gram0_run0Rows.map Grid.ofRows
private theorem box27645_2_gram0_run0_eq : (box27645_2_start.bind (run row27645Orientation.signs 5 0xa092a0722160a2977092)) = box27645_2_gram0_run0 := by decide +kernel

private theorem box27645_2_gram0_run : box27645_2_start.bind (run row27645Orientation.signs 5 0xa092a0722160a2977092) = box27645_2_gram0_run0 :=
  box27645_2_gram0_run0_eq

private def box27645_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_2_gram0_run0 0 0 3 4 (128724775646914) false).map Grid.toRows)
private def box27645_2_gram0_left : Option (Grid 12) := box27645_2_gram0_leftRows.map Grid.ofRows
private theorem box27645_2_gram0_left_eq : splitChild? row27645Orientation.signs box27645_2_gram0_run0 0 0 3 4 (128724775646914) false = box27645_2_gram0_left := by decide +kernel

private def box27645_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_2_gram0_run0 0 0 3 4 (128724775646914) true).map Grid.toRows)
private def box27645_2_gram0_right : Option (Grid 12) := box27645_2_gram0_rightRows.map Grid.ofRows
private theorem box27645_2_gram0_right_eq : splitChild? row27645Orientation.signs box27645_2_gram0_run0 0 0 3 4 (128724775646914) true = box27645_2_gram0_right := by decide +kernel

private def box27645_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram0_left.bind (run row27645Orientation.signs 18 0x609421808230321040818490218082303210408121808230321021808230321080434361))).map Grid.toRows)
private def box27645_2_gram1_run0 : Option (Grid 12) := box27645_2_gram1_run0Rows.map Grid.ofRows
private theorem box27645_2_gram1_run0_eq : (box27645_2_gram0_left.bind (run row27645Orientation.signs 18 0x609421808230321040818490218082303210408121808230321021808230321080434361)) = box27645_2_gram1_run0 := by decide +kernel

private theorem box27645_2_gram1_run : box27645_2_gram0_left.bind (run row27645Orientation.signs 18 0x609421808230321040818490218082303210408121808230321021808230321080434361) = box27645_2_gram1_run0 :=
  box27645_2_gram1_run0_eq

private def box27645_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_2_gram1_run0 0 0 3 4 (91487907783128) false).map Grid.toRows)
private def box27645_2_gram1_left : Option (Grid 12) := box27645_2_gram1_leftRows.map Grid.ofRows
private theorem box27645_2_gram1_left_eq : splitChild? row27645Orientation.signs box27645_2_gram1_run0 0 0 3 4 (91487907783128) false = box27645_2_gram1_left := by decide +kernel

private def box27645_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_2_gram1_run0 0 0 3 4 (91487907783128) true).map Grid.toRows)
private def box27645_2_gram1_right : Option (Grid 12) := box27645_2_gram1_rightRows.map Grid.ofRows
private theorem box27645_2_gram1_right_eq : splitChild? row27645Orientation.signs box27645_2_gram1_run0 0 0 3 4 (91487907783128) true = box27645_2_gram1_right := by decide +kernel

private def box27645_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram1_left.bind (run row27645Orientation.signs 15 0x906490434381408184316021218082308120619481939143804343616120))).map Grid.toRows)
private def box27645_2_gram2_run0 : Option (Grid 12) := box27645_2_gram2_run0Rows.map Grid.ofRows
private theorem box27645_2_gram2_run0_eq : (box27645_2_gram1_left.bind (run row27645Orientation.signs 15 0x906490434381408184316021218082308120619481939143804343616120)) = box27645_2_gram2_run0 := by decide +kernel

private theorem box27645_2_gram2_run : box27645_2_gram1_left.bind (run row27645Orientation.signs 15 0x906490434381408184316021218082308120619481939143804343616120) = box27645_2_gram2_run0 :=
  box27645_2_gram2_run0_eq

def box27645_2_gram2 : Tree 12 := .close 15 0x906490434381408184316021218082308120619481939143804343616120
private theorem box27645_2_gram2_checked : box27645_2_gram2.checkToFrom row27645Orientation.signs (fun _ => false) box27645_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27645_2_gram2_run (by decide +kernel)

private def box27645_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram1_right.bind (run row27645Orientation.signs 27 0x916291326132326192312130321091643261213061203210326160312180823061203210639460948193914380434031218082303210))).map Grid.toRows)
private def box27645_2_gram3_run0 : Option (Grid 12) := box27645_2_gram3_run0Rows.map Grid.ofRows
private theorem box27645_2_gram3_run0_eq : (box27645_2_gram1_right.bind (run row27645Orientation.signs 27 0x916291326132326192312130321091643261213061203210326160312180823061203210639460948193914380434031218082303210)) = box27645_2_gram3_run0 := by decide +kernel

private theorem box27645_2_gram3_run : box27645_2_gram1_right.bind (run row27645Orientation.signs 27 0x916291326132326192312130321091643261213061203210326160312180823061203210639460948193914380434031218082303210) = box27645_2_gram3_run0 :=
  box27645_2_gram3_run0_eq

def box27645_2_gram3 : Tree 12 := .close 27 0x916291326132326192312130321091643261213061203210326160312180823061203210639460948193914380434031218082303210
private theorem box27645_2_gram3_checked : box27645_2_gram3.checkToFrom row27645Orientation.signs (fun _ => false) box27645_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27645_2_gram3_run (by decide +kernel)

def box27645_2_gram1 : Tree 12 := .split 18 0x609421808230321040818490218082303210408121808230321021808230321080434361 3 4 (91487907783128) box27645_2_gram2 box27645_2_gram3
private theorem box27645_2_gram1_checked : box27645_2_gram1.checkToFrom row27645Orientation.signs (fun _ => false) box27645_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27645_2_gram1_run box27645_2_gram1_left_eq box27645_2_gram1_right_eq box27645_2_gram2_checked box27645_2_gram3_checked

private theorem box27645_2_gram4_run : box27645_2_gram0_right.bind (run row27645Orientation.signs 0 0x0) = box27645_2_gram0_right :=
  run_from_zero row27645Orientation.signs 0 box27645_2_gram0_right

private def box27645_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_2_gram0_right 0 0 3 4 (168103508927377) false).map Grid.toRows)
private def box27645_2_gram4_left : Option (Grid 12) := box27645_2_gram4_leftRows.map Grid.ofRows
private theorem box27645_2_gram4_left_eq : splitChild? row27645Orientation.signs box27645_2_gram0_right 0 0 3 4 (168103508927377) false = box27645_2_gram4_left := by decide +kernel

private def box27645_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_2_gram0_right 0 0 3 4 (168103508927377) true).map Grid.toRows)
private def box27645_2_gram4_right : Option (Grid 12) := box27645_2_gram4_rightRows.map Grid.ofRows
private theorem box27645_2_gram4_right_eq : splitChild? row27645Orientation.signs box27645_2_gram0_right 0 0 3 4 (168103508927377) true = box27645_2_gram4_right := by decide +kernel

private def box27645_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram4_left.bind (run row27645Orientation.signs 32 0xa25121303210a28752a382935263536152613261a841a3416321a3402130321065b3a1923261a05121303210a19232615061219021609140612063946094849391434031))).map Grid.toRows)
private def box27645_2_gram5_run0 : Option (Grid 12) := box27645_2_gram5_run0Rows.map Grid.ofRows
private theorem box27645_2_gram5_run0_eq : (box27645_2_gram4_left.bind (run row27645Orientation.signs 32 0xa25121303210a28752a382935263536152613261a841a3416321a3402130321065b3a1923261a05121303210a19232615061219021609140612063946094849391434031)) = box27645_2_gram5_run0 := by decide +kernel

private def box27645_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram5_run0.bind (run row27645Orientation.signs 2 0xa2512130))).map Grid.toRows)
private def box27645_2_gram5_run32 : Option (Grid 12) := box27645_2_gram5_run32Rows.map Grid.ofRows
private theorem box27645_2_gram5_run32_eq : (box27645_2_gram5_run0.bind (run row27645Orientation.signs 2 0xa2512130)) = box27645_2_gram5_run32 := by decide +kernel

private theorem box27645_2_gram5_run : box27645_2_gram4_left.bind (run row27645Orientation.signs 34 0xa25121303210a28752a382935263536152613261a841a3416321a3402130321065b3a1923261a05121303210a19232615061219021609140612063946094849391434031) = box27645_2_gram5_run32 :=
  run_from_eq row27645Orientation.signs 32 2 0xa25121303210a28752a382935263536152613261a841a3416321a3402130321065b3a1923261a05121303210a19232615061219021609140612063946094849391434031 box27645_2_gram5_run0_eq (box27645_2_gram5_run32_eq)

def box27645_2_gram5 : Tree 12 := .close 34 0xa25121303210a28752a382935263536152613261a841a3416321a3402130321065b3a1923261a05121303210a19232615061219021609140612063946094849391434031
private theorem box27645_2_gram5_checked : box27645_2_gram5.checkToFrom row27645Orientation.signs (fun _ => false) box27645_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27645_2_gram5_run (by decide +kernel)

private def box27645_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram4_right.bind (run row27645Orientation.signs 32 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097a0b46184b08465b352a352638163ba53a192869152613261a3418041a290a9402130321070a9b398b496b986a0b4b0a46184b08486b38163ba53a19286913261a340213032106184ba638163a6538691a0913261a051a3418041a340213032106184b06465b38163a19286913261506121906394609491848493864391434031))).map Grid.toRows)
private def box27645_2_gram6_run0 : Option (Grid 12) := box27645_2_gram6_run0Rows.map Grid.ofRows
private theorem box27645_2_gram6_run0_eq : (box27645_2_gram4_right.bind (run row27645Orientation.signs 32 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097a0b46184b08465b352a352638163ba53a192869152613261a3418041a290a9402130321070a9b398b496b986a0b4b0a46184b08486b38163ba53a19286913261a340213032106184ba638163a6538691a0913261a051a3418041a340213032106184b06465b38163a19286913261506121906394609491848493864391434031)) = box27645_2_gram6_run0 := by decide +kernel

private def box27645_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram6_run0.bind (run row27645Orientation.signs 32 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097a0b46184b08465b352a352638163ba53a192869152613261a3418041a290a9402130321070a9b398b496b986a0b4b0a46184b08486b38163ba53a19286913261))).map Grid.toRows)
private def box27645_2_gram6_run32 : Option (Grid 12) := box27645_2_gram6_run32Rows.map Grid.ofRows
private theorem box27645_2_gram6_run32_eq : (box27645_2_gram6_run0.bind (run row27645Orientation.signs 32 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097a0b46184b08465b352a352638163ba53a192869152613261a3418041a290a9402130321070a9b398b496b986a0b4b0a46184b08486b38163ba53a19286913261)) = box27645_2_gram6_run32 := by decide +kernel

private def box27645_2_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram6_run32.bind (run row27645Orientation.signs 32 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097))).map Grid.toRows)
private def box27645_2_gram6_run64 : Option (Grid 12) := box27645_2_gram6_run64Rows.map Grid.ofRows
private theorem box27645_2_gram6_run64_eq : (box27645_2_gram6_run32.bind (run row27645Orientation.signs 32 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097)) = box27645_2_gram6_run64 := by decide +kernel

private def box27645_2_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_2_gram6_run64.bind (run row27645Orientation.signs 11 0xa684a864a6b38693ba53a872a352a64242818261a251))).map Grid.toRows)
private def box27645_2_gram6_run96 : Option (Grid 12) := box27645_2_gram6_run96Rows.map Grid.ofRows
private theorem box27645_2_gram6_run96_eq : (box27645_2_gram6_run64.bind (run row27645Orientation.signs 11 0xa684a864a6b38693ba53a872a352a64242818261a251)) = box27645_2_gram6_run96 := by decide +kernel

private theorem box27645_2_gram6_run : box27645_2_gram4_right.bind (run row27645Orientation.signs 107 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097a0b46184b08465b352a352638163ba53a192869152613261a3418041a290a9402130321070a9b398b496b986a0b4b0a46184b08486b38163ba53a19286913261a340213032106184ba638163a6538691a0913261a051a3418041a340213032106184b06465b38163a19286913261506121906394609491848493864391434031) = box27645_2_gram6_run96 :=
  run_from_eq row27645Orientation.signs 32 75 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097a0b46184b08465b352a352638163ba53a192869152613261a3418041a290a9402130321070a9b398b496b986a0b4b0a46184b08486b38163ba53a19286913261a340213032106184ba638163a6538691a0913261a051a3418041a340213032106184b06465b38163a19286913261506121906394609491848493864391434031 box27645_2_gram6_run0_eq (run_from_eq row27645Orientation.signs 32 43 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097a0b46184b08465b352a352638163ba53a192869152613261a3418041a290a9402130321070a9b398b496b986a0b4b0a46184b08486b38163ba53a19286913261 box27645_2_gram6_run32_eq (run_from_eq row27645Orientation.signs 32 11 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097 box27645_2_gram6_run64_eq (box27645_2_gram6_run96_eq)))

def box27645_2_gram6 : Tree 12 := .close 107 0xa684a864a6b38693ba53a872a352a64242818261a251a341423186216321532121303210b39882a7a297b986618452a38693829352638163a392a192613286913261a251a841a34163215321a94021303210a297a097a0b46184b08465b352a352638163ba53a192869152613261a3418041a290a9402130321070a9b398b496b986a0b4b0a46184b08486b38163ba53a19286913261a340213032106184ba638163a6538691a0913261a051a3418041a340213032106184b06465b38163a19286913261506121906394609491848493864391434031
private theorem box27645_2_gram6_checked : box27645_2_gram6.checkToFrom row27645Orientation.signs (fun _ => false) box27645_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27645_2_gram6_run (by decide +kernel)

def box27645_2_gram4 : Tree 12 := .split 0 0x0 3 4 (168103508927377) box27645_2_gram5 box27645_2_gram6
private theorem box27645_2_gram4_checked : box27645_2_gram4.checkToFrom row27645Orientation.signs (fun _ => false) box27645_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27645_2_gram4_run box27645_2_gram4_left_eq box27645_2_gram4_right_eq box27645_2_gram5_checked box27645_2_gram6_checked

def box27645_2_gram0 : Tree 12 := .split 5 0xa092a0722160a2977092 3 4 (128724775646914) box27645_2_gram1 box27645_2_gram4
private theorem box27645_2_gram0_checked : box27645_2_gram0.checkToFrom row27645Orientation.signs (fun _ => false) box27645_2_start = true :=
  Tree.checkToFrom_split_eq box27645_2_gram0_run box27645_2_gram0_left_eq box27645_2_gram0_right_eq box27645_2_gram1_checked box27645_2_gram4_checked

def box27645_2 : CoherenceTree 12 := .box box27645_2_gram0

theorem box27645_2_checked : box27645_2.withAngles row27645Pattern row27645Orientation.signs row27645Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27645Pattern) (s := row27645Orientation.signs) (cuts := row27645Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box27645_2_gram0)
    box27645_2_start_eq box27645_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
