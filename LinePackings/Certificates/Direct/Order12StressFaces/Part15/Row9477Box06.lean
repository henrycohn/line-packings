module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9477 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9477_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9477Pattern row9477Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box9477_6_start : Option (Grid 12) := box9477_6_startRows.map Grid.ofRows
private theorem box9477_6_start_eq : (some (angleStart row9477Pattern row9477Cuts (208959985835573, 209329421742506))) = box9477_6_start := by decide +kernel

private def box9477_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_start.bind (run row9477Orientation.signs 12 0x4031438043104031438043104031438043714021214086a4))).map Grid.toRows)
private def box9477_6_gram0_run0 : Option (Grid 12) := box9477_6_gram0_run0Rows.map Grid.ofRows
private theorem box9477_6_gram0_run0_eq : (box9477_6_start.bind (run row9477Orientation.signs 12 0x4031438043104031438043104031438043714021214086a4)) = box9477_6_gram0_run0 := by decide +kernel

private theorem box9477_6_gram0_run : box9477_6_start.bind (run row9477Orientation.signs 12 0x4031438043104031438043104031438043714021214086a4) = box9477_6_gram0_run0 :=
  box9477_6_gram0_run0_eq

private def box9477_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_6_gram0_run0 0 0 4 7 (-130497269590320) false).map Grid.toRows)
private def box9477_6_gram0_left : Option (Grid 12) := box9477_6_gram0_leftRows.map Grid.ofRows
private theorem box9477_6_gram0_left_eq : splitChild? row9477Orientation.signs box9477_6_gram0_run0 0 0 4 7 (-130497269590320) false = box9477_6_gram0_left := by decide +kernel

private def box9477_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_6_gram0_run0 0 0 4 7 (-130497269590320) true).map Grid.toRows)
private def box9477_6_gram0_right : Option (Grid 12) := box9477_6_gram0_rightRows.map Grid.ofRows
private theorem box9477_6_gram0_right_eq : splitChild? row9477Orientation.signs box9477_6_gram0_run0 0 0 4 7 (-130497269590320) true = box9477_6_gram0_right := by decide +kernel

private def box9477_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram0_left.bind (run row9477Orientation.signs 32 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b621b6b284b1728642438082402130321086baa6b872982130321086baa6b882b6864286baa6b882b6864240314380824086baa6b882b621b6b284864240314380824086baa6b882b64031438086baa6b8823140314380321086baa6b821b6b184b2438031403143803240214086baa6b8b4878174437182414031438043103210))).map Grid.toRows)
private def box9477_6_gram1_run0 : Option (Grid 12) := box9477_6_gram1_run0Rows.map Grid.ofRows
private theorem box9477_6_gram1_run0_eq : (box9477_6_gram0_left.bind (run row9477Orientation.signs 32 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b621b6b284b1728642438082402130321086baa6b872982130321086baa6b882b6864286baa6b882b6864240314380824086baa6b882b621b6b284864240314380824086baa6b882b64031438086baa6b8823140314380321086baa6b821b6b184b2438031403143803240214086baa6b8b4878174437182414031438043103210)) = box9477_6_gram1_run0 := by decide +kernel

private def box9477_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram1_run0.bind (run row9477Orientation.signs 32 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b621b6b284b1728642438082402130321086baa6b872982130321086baa6b882b6864286baa6b882b6864240314380824086baa6b882b621b6b284864240314380))).map Grid.toRows)
private def box9477_6_gram1_run32 : Option (Grid 12) := box9477_6_gram1_run32Rows.map Grid.ofRows
private theorem box9477_6_gram1_run32_eq : (box9477_6_gram1_run0.bind (run row9477Orientation.signs 32 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b621b6b284b1728642438082402130321086baa6b872982130321086baa6b882b6864286baa6b882b6864240314380824086baa6b882b621b6b284864240314380)) = box9477_6_gram1_run32 := by decide +kernel

private def box9477_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram1_run32.bind (run row9477Orientation.signs 24 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b6))).map Grid.toRows)
private def box9477_6_gram1_run64 : Option (Grid 12) := box9477_6_gram1_run64Rows.map Grid.ofRows
private theorem box9477_6_gram1_run64_eq : (box9477_6_gram1_run32.bind (run row9477Orientation.signs 24 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b6)) = box9477_6_gram1_run64 := by decide +kernel

private theorem box9477_6_gram1_run : box9477_6_gram0_left.bind (run row9477Orientation.signs 88 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b621b6b284b1728642438082402130321086baa6b872982130321086baa6b882b6864286baa6b882b6864240314380824086baa6b882b621b6b284864240314380824086baa6b882b64031438086baa6b8823140314380321086baa6b821b6b184b2438031403143803240214086baa6b8b4878174437182414031438043103210) = box9477_6_gram1_run64 :=
  run_from_eq row9477Orientation.signs 32 56 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b621b6b284b1728642438082402130321086baa6b872982130321086baa6b882b6864286baa6b882b6864240314380824086baa6b882b621b6b284864240314380824086baa6b882b64031438086baa6b8823140314380321086baa6b821b6b184b2438031403143803240214086baa6b8b4878174437182414031438043103210 box9477_6_gram1_run0_eq (run_from_eq row9477Orientation.signs 32 24 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b621b6b284b1728642438082402130321086baa6b872982130321086baa6b882b6864286baa6b882b6864240314380824086baa6b882b621b6b284864240314380 box9477_6_gram1_run32_eq (box9477_6_gram1_run64_eq))

private def box9477_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_6_gram1_run64 0 0 3 4 (84507537405679) false).map Grid.toRows)
private def box9477_6_gram1_left : Option (Grid 12) := box9477_6_gram1_leftRows.map Grid.ofRows
private theorem box9477_6_gram1_left_eq : splitChild? row9477Orientation.signs box9477_6_gram1_run64 0 0 3 4 (84507537405679) false = box9477_6_gram1_left := by decide +kernel

private def box9477_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_6_gram1_run64 0 0 3 4 (84507537405679) true).map Grid.toRows)
private def box9477_6_gram1_right : Option (Grid 12) := box9477_6_gram1_rightRows.map Grid.ofRows
private theorem box9477_6_gram1_right_eq : splitChild? row9477Orientation.signs box9477_6_gram1_run64 0 0 3 4 (84507537405679) true = box9477_6_gram1_right := by decide +kernel

private def box9477_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram1_left.bind (run row9477Orientation.signs 19 0xb0838043b362b0626342604243804280324082b6b284b084608440838043b0628642b4323210))).map Grid.toRows)
private def box9477_6_gram2_run0 : Option (Grid 12) := box9477_6_gram2_run0Rows.map Grid.ofRows
private theorem box9477_6_gram2_run0_eq : (box9477_6_gram1_left.bind (run row9477Orientation.signs 19 0xb0838043b362b0626342604243804280324082b6b284b084608440838043b0628642b4323210)) = box9477_6_gram2_run0 := by decide +kernel

private theorem box9477_6_gram2_run : box9477_6_gram1_left.bind (run row9477Orientation.signs 19 0xb0838043b362b0626342604243804280324082b6b284b084608440838043b0628642b4323210) = box9477_6_gram2_run0 :=
  box9477_6_gram2_run0_eq

def box9477_6_gram2 : Tree 12 := .close 19 0xb0838043b362b0626342604243804280324082b6b284b084608440838043b0628642b4323210
private theorem box9477_6_gram2_checked : box9477_6_gram2.checkToFrom row9477Orientation.signs (fun _ => false) box9477_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box9477_6_gram2_run (by decide +kernel)

private def box9477_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram1_right.bind (run row9477Orientation.signs 1 0x7043))).map Grid.toRows)
private def box9477_6_gram3_run0 : Option (Grid 12) := box9477_6_gram3_run0Rows.map Grid.ofRows
private theorem box9477_6_gram3_run0_eq : (box9477_6_gram1_right.bind (run row9477Orientation.signs 1 0x7043)) = box9477_6_gram3_run0 := by decide +kernel

private theorem box9477_6_gram3_run : box9477_6_gram1_right.bind (run row9477Orientation.signs 1 0x7043) = box9477_6_gram3_run0 :=
  box9477_6_gram3_run0_eq

def box9477_6_gram3 : Tree 12 := .close 1 0x7043
private theorem box9477_6_gram3_checked : box9477_6_gram3.checkToFrom row9477Orientation.signs (fun _ => false) box9477_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box9477_6_gram3_run (by decide +kernel)

def box9477_6_gram1 : Tree 12 := .split 88 0x86baa6b882b6b2842184864282402130321086baa6b882b686baa6b821b6b1848642b43240312130321086baa6b882b621b6b284b1728642438082402130321086baa6b872982130321086baa6b882b6864286baa6b882b6864240314380824086baa6b882b621b6b284864240314380824086baa6b882b64031438086baa6b8823140314380321086baa6b821b6b184b2438031403143803240214086baa6b8b4878174437182414031438043103210 3 4 (84507537405679) box9477_6_gram2 box9477_6_gram3
private theorem box9477_6_gram1_checked : box9477_6_gram1.checkToFrom row9477Orientation.signs (fun _ => false) box9477_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box9477_6_gram1_run box9477_6_gram1_left_eq box9477_6_gram1_right_eq box9477_6_gram2_checked box9477_6_gram3_checked

private def box9477_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram0_right.bind (run row9477Orientation.signs 26 0x86baa6b88241403143804310321086baa6b840314380431086baa6b840314380431086baa6b886baa6b840314380431086baa6b8))).map Grid.toRows)
private def box9477_6_gram4_run0 : Option (Grid 12) := box9477_6_gram4_run0Rows.map Grid.ofRows
private theorem box9477_6_gram4_run0_eq : (box9477_6_gram0_right.bind (run row9477Orientation.signs 26 0x86baa6b88241403143804310321086baa6b840314380431086baa6b840314380431086baa6b886baa6b840314380431086baa6b8)) = box9477_6_gram4_run0 := by decide +kernel

private theorem box9477_6_gram4_run : box9477_6_gram0_right.bind (run row9477Orientation.signs 26 0x86baa6b88241403143804310321086baa6b840314380431086baa6b840314380431086baa6b886baa6b840314380431086baa6b8) = box9477_6_gram4_run0 :=
  box9477_6_gram4_run0_eq

private def box9477_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_6_gram4_run0 0 0 3 4 (100065287445809) false).map Grid.toRows)
private def box9477_6_gram4_left : Option (Grid 12) := box9477_6_gram4_leftRows.map Grid.ofRows
private theorem box9477_6_gram4_left_eq : splitChild? row9477Orientation.signs box9477_6_gram4_run0 0 0 3 4 (100065287445809) false = box9477_6_gram4_left := by decide +kernel

private def box9477_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_6_gram4_run0 0 0 3 4 (100065287445809) true).map Grid.toRows)
private def box9477_6_gram4_right : Option (Grid 12) := box9477_6_gram4_rightRows.map Grid.ofRows
private theorem box9477_6_gram4_right_eq : splitChild? row9477Orientation.signs box9477_6_gram4_run0 0 0 3 4 (100065287445809) true = box9477_6_gram4_right := by decide +kernel

private def box9477_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram4_left.bind (run row9477Orientation.signs 32 0x40b84082b06280426042824042b882b64276b28460848642824086baa6b842b8729882b642768642b43240314380824086baa6b8729882b64276b2848642b43240314380824086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b8814340314380))).map Grid.toRows)
private def box9477_6_gram5_run0 : Option (Grid 12) := box9477_6_gram5_run0Rows.map Grid.ofRows
private theorem box9477_6_gram5_run0_eq : (box9477_6_gram4_left.bind (run row9477Orientation.signs 32 0x40b84082b06280426042824042b882b64276b28460848642824086baa6b842b8729882b642768642b43240314380824086baa6b8729882b64276b2848642b43240314380824086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b8814340314380)) = box9477_6_gram5_run0 := by decide +kernel

private def box9477_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram5_run0.bind (run row9477Orientation.signs 25 0x40b84082b06280426042824042b882b64276b28460848642824086baa6b842b8729882b642768642b43240314380824086ba))).map Grid.toRows)
private def box9477_6_gram5_run32 : Option (Grid 12) := box9477_6_gram5_run32Rows.map Grid.ofRows
private theorem box9477_6_gram5_run32_eq : (box9477_6_gram5_run0.bind (run row9477Orientation.signs 25 0x40b84082b06280426042824042b882b64276b28460848642824086baa6b842b8729882b642768642b43240314380824086ba)) = box9477_6_gram5_run32 := by decide +kernel

private theorem box9477_6_gram5_run : box9477_6_gram4_left.bind (run row9477Orientation.signs 57 0x40b84082b06280426042824042b882b64276b28460848642824086baa6b842b8729882b642768642b43240314380824086baa6b8729882b64276b2848642b43240314380824086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b8814340314380) = box9477_6_gram5_run32 :=
  run_from_eq row9477Orientation.signs 32 25 0x40b84082b06280426042824042b882b64276b28460848642824086baa6b842b8729882b642768642b43240314380824086baa6b8729882b64276b2848642b43240314380824086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b8814340314380 box9477_6_gram5_run0_eq (box9477_6_gram5_run32_eq)

def box9477_6_gram5 : Tree 12 := .close 57 0x40b84082b06280426042824042b882b64276b28460848642824086baa6b842b8729882b642768642b43240314380824086baa6b8729882b64276b2848642b43240314380824086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b8814340314380
private theorem box9477_6_gram5_checked : box9477_6_gram5.checkToFrom row9477Orientation.signs (fun _ => false) box9477_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box9477_6_gram5_run (by decide +kernel)

private def box9477_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_6_gram4_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031))).map Grid.toRows)
private def box9477_6_gram6_run0 : Option (Grid 12) := box9477_6_gram6_run0Rows.map Grid.ofRows
private theorem box9477_6_gram6_run0_eq : (box9477_6_gram4_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031)) = box9477_6_gram6_run0 := by decide +kernel

private theorem box9477_6_gram6_run : box9477_6_gram4_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031) = box9477_6_gram6_run0 :=
  box9477_6_gram6_run0_eq

def box9477_6_gram6 : Tree 12 := .close 8 0x312032b6b24321436342324043104031
private theorem box9477_6_gram6_checked : box9477_6_gram6.checkToFrom row9477Orientation.signs (fun _ => false) box9477_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box9477_6_gram6_run (by decide +kernel)

def box9477_6_gram4 : Tree 12 := .split 26 0x86baa6b88241403143804310321086baa6b840314380431086baa6b840314380431086baa6b886baa6b840314380431086baa6b8 3 4 (100065287445809) box9477_6_gram5 box9477_6_gram6
private theorem box9477_6_gram4_checked : box9477_6_gram4.checkToFrom row9477Orientation.signs (fun _ => false) box9477_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box9477_6_gram4_run box9477_6_gram4_left_eq box9477_6_gram4_right_eq box9477_6_gram5_checked box9477_6_gram6_checked

def box9477_6_gram0 : Tree 12 := .split 12 0x4031438043104031438043104031438043714021214086a4 4 7 (-130497269590320) box9477_6_gram1 box9477_6_gram4
private theorem box9477_6_gram0_checked : box9477_6_gram0.checkToFrom row9477Orientation.signs (fun _ => false) box9477_6_start = true :=
  Tree.checkToFrom_split_eq box9477_6_gram0_run box9477_6_gram0_left_eq box9477_6_gram0_right_eq box9477_6_gram1_checked box9477_6_gram4_checked

def box9477_6 : CoherenceTree 12 := .box box9477_6_gram0

theorem box9477_6_checked : box9477_6.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9477Pattern) (s := row9477Orientation.signs) (cuts := row9477Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box9477_6_gram0)
    box9477_6_start_eq box9477_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
