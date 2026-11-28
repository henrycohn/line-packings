module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box13174_8_start : Option (Grid 12) := box13174_8_startRows.map Grid.ofRows
private theorem box13174_8_start_eq : (some (angleStart row13174Pattern row13174Cuts (208590549928640, 208959985835573))) = box13174_8_start := by decide +kernel

private def box13174_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_start.bind (run row13174Orientation.signs 6 0x86b986baa5b850835173a072))).map Grid.toRows)
private def box13174_8_gram0_run0 : Option (Grid 12) := box13174_8_gram0_run0Rows.map Grid.ofRows
private theorem box13174_8_gram0_run0_eq : (box13174_8_start.bind (run row13174Orientation.signs 6 0x86b986baa5b850835173a072)) = box13174_8_gram0_run0 := by decide +kernel

private theorem box13174_8_gram0_run : box13174_8_start.bind (run row13174Orientation.signs 6 0x86b986baa5b850835173a072) = box13174_8_gram0_run0 :=
  box13174_8_gram0_run0_eq

private def box13174_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_8_gram0_run0 0 0 5 10 (123686089444520) false).map Grid.toRows)
private def box13174_8_gram0_left : Option (Grid 12) := box13174_8_gram0_leftRows.map Grid.ofRows
private theorem box13174_8_gram0_left_eq : splitChild? row13174Orientation.signs box13174_8_gram0_run0 0 0 5 10 (123686089444520) false = box13174_8_gram0_left := by decide +kernel

private def box13174_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_8_gram0_run0 0 0 5 10 (123686089444520) true).map Grid.toRows)
private def box13174_8_gram0_right : Option (Grid 12) := box13174_8_gram0_rightRows.map Grid.ofRows
private theorem box13174_8_gram0_right_eq : splitChild? row13174Orientation.signs box13174_8_gram0_run0 0 0 5 10 (123686089444520) true = box13174_8_gram0_right := by decide +kernel

private theorem box13174_8_gram1_run : box13174_8_gram0_left.bind (run row13174Orientation.signs 0 0x0) = box13174_8_gram0_left :=
  run_from_zero row13174Orientation.signs 0 box13174_8_gram0_left

private def box13174_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_8_gram0_left 0 0 5 10 (87150922805045) false).map Grid.toRows)
private def box13174_8_gram1_left : Option (Grid 12) := box13174_8_gram1_leftRows.map Grid.ofRows
private theorem box13174_8_gram1_left_eq : splitChild? row13174Orientation.signs box13174_8_gram0_left 0 0 5 10 (87150922805045) false = box13174_8_gram1_left := by decide +kernel

private def box13174_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_8_gram0_left 0 0 5 10 (87150922805045) true).map Grid.toRows)
private def box13174_8_gram1_right : Option (Grid 12) := box13174_8_gram1_rightRows.map Grid.ofRows
private theorem box13174_8_gram1_right_eq : splitChild? row13174Orientation.signs box13174_8_gram0_left 0 0 5 10 (87150922805045) true = box13174_8_gram1_right := by decide +kernel

private def box13174_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram1_left.bind (run row13174Orientation.signs 32 0x3041409890a6a086a0545062605265a860a8a054506286b960a8b9a46084a974a0545043403174baa9b8b7a543a5b8758475a3754375a57474ba65a854a7a8b5b7a5))).map Grid.toRows)
private def box13174_8_gram2_run0 : Option (Grid 12) := box13174_8_gram2_run0Rows.map Grid.ofRows
private theorem box13174_8_gram2_run0_eq : (box13174_8_gram1_left.bind (run row13174Orientation.signs 32 0x3041409890a6a086a0545062605265a860a8a054506286b960a8b9a46084a974a0545043403174baa9b8b7a543a5b8758475a3754375a57474ba65a854a7a8b5b7a5)) = box13174_8_gram2_run0 := by decide +kernel

private def box13174_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram2_run0.bind (run row13174Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13174_8_gram2_run32 : Option (Grid 12) := box13174_8_gram2_run32Rows.map Grid.ofRows
private theorem box13174_8_gram2_run32_eq : (box13174_8_gram2_run0.bind (run row13174Orientation.signs 1 0x3041)) = box13174_8_gram2_run32 := by decide +kernel

private theorem box13174_8_gram2_run : box13174_8_gram1_left.bind (run row13174Orientation.signs 33 0x3041409890a6a086a0545062605265a860a8a054506286b960a8b9a46084a974a0545043403174baa9b8b7a543a5b8758475a3754375a57474ba65a854a7a8b5b7a5) = box13174_8_gram2_run32 :=
  run_from_eq row13174Orientation.signs 32 1 0x3041409890a6a086a0545062605265a860a8a054506286b960a8b9a46084a974a0545043403174baa9b8b7a543a5b8758475a3754375a57474ba65a854a7a8b5b7a5 box13174_8_gram2_run0_eq (box13174_8_gram2_run32_eq)

def box13174_8_gram2 : Tree 12 := .close 33 0x3041409890a6a086a0545062605265a860a8a054506286b960a8b9a46084a974a0545043403174baa9b8b7a543a5b8758475a3754375a57474ba65a854a7a8b5b7a5
private theorem box13174_8_gram2_checked : box13174_8_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box13174_8_gram2_run (by decide +kernel)

private def box13174_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram1_right.bind (run row13174Orientation.signs 5 0x4031437574ba54bab7a5))).map Grid.toRows)
private def box13174_8_gram3_run0 : Option (Grid 12) := box13174_8_gram3_run0Rows.map Grid.ofRows
private theorem box13174_8_gram3_run0_eq : (box13174_8_gram1_right.bind (run row13174Orientation.signs 5 0x4031437574ba54bab7a5)) = box13174_8_gram3_run0 := by decide +kernel

private theorem box13174_8_gram3_run : box13174_8_gram1_right.bind (run row13174Orientation.signs 5 0x4031437574ba54bab7a5) = box13174_8_gram3_run0 :=
  box13174_8_gram3_run0_eq

private def box13174_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_8_gram3_run0 0 0 5 10 (105418506124782) false).map Grid.toRows)
private def box13174_8_gram3_left : Option (Grid 12) := box13174_8_gram3_leftRows.map Grid.ofRows
private theorem box13174_8_gram3_left_eq : splitChild? row13174Orientation.signs box13174_8_gram3_run0 0 0 5 10 (105418506124782) false = box13174_8_gram3_left := by decide +kernel

private def box13174_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_8_gram3_run0 0 0 5 10 (105418506124782) true).map Grid.toRows)
private def box13174_8_gram3_right : Option (Grid 12) := box13174_8_gram3_rightRows.map Grid.ofRows
private theorem box13174_8_gram3_right_eq : splitChild? row13174Orientation.signs box13174_8_gram3_run0 0 0 5 10 (105418506124782) true = box13174_8_gram3_right := by decide +kernel

private def box13174_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram3_left.bind (run row13174Orientation.signs 32 0x429792a6a28572858253425382a032a0a296a086a05480a350a3506260529271425140312130431086b9a9b8b6a865a860a8a086b9a4a05450435062403132a0431086b9a9b8b6a865a860a8a296b9a4a054504392714031213086b9a9b8b6a850a8b8754375b9a4a97491745174a0544031327074ba54baa9b850a8b8a5b7a543a5a875a375a0547053))).map Grid.toRows)
private def box13174_8_gram4_run0 : Option (Grid 12) := box13174_8_gram4_run0Rows.map Grid.ofRows
private theorem box13174_8_gram4_run0_eq : (box13174_8_gram3_left.bind (run row13174Orientation.signs 32 0x429792a6a28572858253425382a032a0a296a086a05480a350a3506260529271425140312130431086b9a9b8b6a865a860a8a086b9a4a05450435062403132a0431086b9a9b8b6a865a860a8a296b9a4a054504392714031213086b9a9b8b6a850a8b8754375b9a4a97491745174a0544031327074ba54baa9b850a8b8a5b7a543a5a875a375a0547053)) = box13174_8_gram4_run0 := by decide +kernel

private def box13174_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram4_run0.bind (run row13174Orientation.signs 32 0x429792a6a28572858253425382a032a0a296a086a05480a350a3506260529271425140312130431086b9a9b8b6a865a860a8a086b9a4a05450435062403132a0431086b9a9b8b6a865a8))).map Grid.toRows)
private def box13174_8_gram4_run32 : Option (Grid 12) := box13174_8_gram4_run32Rows.map Grid.ofRows
private theorem box13174_8_gram4_run32_eq : (box13174_8_gram4_run0.bind (run row13174Orientation.signs 32 0x429792a6a28572858253425382a032a0a296a086a05480a350a3506260529271425140312130431086b9a9b8b6a865a860a8a086b9a4a05450435062403132a0431086b9a9b8b6a865a8)) = box13174_8_gram4_run32 := by decide +kernel

private def box13174_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram4_run32.bind (run row13174Orientation.signs 5 0x429792a6a28572858253))).map Grid.toRows)
private def box13174_8_gram4_run64 : Option (Grid 12) := box13174_8_gram4_run64Rows.map Grid.ofRows
private theorem box13174_8_gram4_run64_eq : (box13174_8_gram4_run32.bind (run row13174Orientation.signs 5 0x429792a6a28572858253)) = box13174_8_gram4_run64 := by decide +kernel

private theorem box13174_8_gram4_run : box13174_8_gram3_left.bind (run row13174Orientation.signs 69 0x429792a6a28572858253425382a032a0a296a086a05480a350a3506260529271425140312130431086b9a9b8b6a865a860a8a086b9a4a05450435062403132a0431086b9a9b8b6a865a860a8a296b9a4a054504392714031213086b9a9b8b6a850a8b8754375b9a4a97491745174a0544031327074ba54baa9b850a8b8a5b7a543a5a875a375a0547053) = box13174_8_gram4_run64 :=
  run_from_eq row13174Orientation.signs 32 37 0x429792a6a28572858253425382a032a0a296a086a05480a350a3506260529271425140312130431086b9a9b8b6a865a860a8a086b9a4a05450435062403132a0431086b9a9b8b6a865a860a8a296b9a4a054504392714031213086b9a9b8b6a850a8b8754375b9a4a97491745174a0544031327074ba54baa9b850a8b8a5b7a543a5a875a375a0547053 box13174_8_gram4_run0_eq (run_from_eq row13174Orientation.signs 32 5 0x429792a6a28572858253425382a032a0a296a086a05480a350a3506260529271425140312130431086b9a9b8b6a865a860a8a086b9a4a05450435062403132a0431086b9a9b8b6a865a8 box13174_8_gram4_run32_eq (box13174_8_gram4_run64_eq))

def box13174_8_gram4 : Tree 12 := .close 69 0x429792a6a28572858253425382a032a0a296a086a05480a350a3506260529271425140312130431086b9a9b8b6a865a860a8a086b9a4a05450435062403132a0431086b9a9b8b6a865a860a8a296b9a4a054504392714031213086b9a9b8b6a850a8b8754375b9a4a97491745174a0544031327074ba54baa9b850a8b8a5b7a543a5a875a375a0547053
private theorem box13174_8_gram4_checked : box13174_8_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13174_8_gram4_run (by decide +kernel)

private def box13174_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram3_right.bind (run row13174Orientation.signs 32 0x219792a672b5b7a5a985a285a875a5b495a49184a97492749174817482a381a371a3b253a253425332a0213084ba74ba54baa9b897b895b832a74297b296a296b8a5b7a5b3a543a5a985b875a875a375a5b4b9a4a97495749274a154a05451a3425350434271b341a03140312130431074ba54baa9b8b6a832a7b1a7b8a5b7a543a542a5a875a375a05440314310))).map Grid.toRows)
private def box13174_8_gram5_run0 : Option (Grid 12) := box13174_8_gram5_run0Rows.map Grid.ofRows
private theorem box13174_8_gram5_run0_eq : (box13174_8_gram3_right.bind (run row13174Orientation.signs 32 0x219792a672b5b7a5a985a285a875a5b495a49184a97492749174817482a381a371a3b253a253425332a0213084ba74ba54baa9b897b895b832a74297b296a296b8a5b7a5b3a543a5a985b875a875a375a5b4b9a4a97495749274a154a05451a3425350434271b341a03140312130431074ba54baa9b8b6a832a7b1a7b8a5b7a543a542a5a875a375a05440314310)) = box13174_8_gram5_run0 := by decide +kernel

private def box13174_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram5_run0.bind (run row13174Orientation.signs 32 0x219792a672b5b7a5a985a285a875a5b495a49184a97492749174817482a381a371a3b253a253425332a0213084ba74ba54baa9b897b895b832a74297b296a296b8a5b7a5b3a543a5a985b875a875))).map Grid.toRows)
private def box13174_8_gram5_run32 : Option (Grid 12) := box13174_8_gram5_run32Rows.map Grid.ofRows
private theorem box13174_8_gram5_run32_eq : (box13174_8_gram5_run0.bind (run row13174Orientation.signs 32 0x219792a672b5b7a5a985a285a875a5b495a49184a97492749174817482a381a371a3b253a253425332a0213084ba74ba54baa9b897b895b832a74297b296a296b8a5b7a5b3a543a5a985b875a875)) = box13174_8_gram5_run32 := by decide +kernel

private def box13174_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram5_run32.bind (run row13174Orientation.signs 7 0x219792a672b5b7a5a985a285a875))).map Grid.toRows)
private def box13174_8_gram5_run64 : Option (Grid 12) := box13174_8_gram5_run64Rows.map Grid.ofRows
private theorem box13174_8_gram5_run64_eq : (box13174_8_gram5_run32.bind (run row13174Orientation.signs 7 0x219792a672b5b7a5a985a285a875)) = box13174_8_gram5_run64 := by decide +kernel

private theorem box13174_8_gram5_run : box13174_8_gram3_right.bind (run row13174Orientation.signs 71 0x219792a672b5b7a5a985a285a875a5b495a49184a97492749174817482a381a371a3b253a253425332a0213084ba74ba54baa9b897b895b832a74297b296a296b8a5b7a5b3a543a5a985b875a875a375a5b4b9a4a97495749274a154a05451a3425350434271b341a03140312130431074ba54baa9b8b6a832a7b1a7b8a5b7a543a542a5a875a375a05440314310) = box13174_8_gram5_run64 :=
  run_from_eq row13174Orientation.signs 32 39 0x219792a672b5b7a5a985a285a875a5b495a49184a97492749174817482a381a371a3b253a253425332a0213084ba74ba54baa9b897b895b832a74297b296a296b8a5b7a5b3a543a5a985b875a875a375a5b4b9a4a97495749274a154a05451a3425350434271b341a03140312130431074ba54baa9b8b6a832a7b1a7b8a5b7a543a542a5a875a375a05440314310 box13174_8_gram5_run0_eq (run_from_eq row13174Orientation.signs 32 7 0x219792a672b5b7a5a985a285a875a5b495a49184a97492749174817482a381a371a3b253a253425332a0213084ba74ba54baa9b897b895b832a74297b296a296b8a5b7a5b3a543a5a985b875a875 box13174_8_gram5_run32_eq (box13174_8_gram5_run64_eq))

def box13174_8_gram5 : Tree 12 := .close 71 0x219792a672b5b7a5a985a285a875a5b495a49184a97492749174817482a381a371a3b253a253425332a0213084ba74ba54baa9b897b895b832a74297b296a296b8a5b7a5b3a543a5a985b875a875a375a5b4b9a4a97495749274a154a05451a3425350434271b341a03140312130431074ba54baa9b8b6a832a7b1a7b8a5b7a543a542a5a875a375a05440314310
private theorem box13174_8_gram5_checked : box13174_8_gram5.checkToFrom row13174Orientation.signs (fun _ => false) box13174_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box13174_8_gram5_run (by decide +kernel)

def box13174_8_gram3 : Tree 12 := .split 5 0x4031437574ba54bab7a5 5 10 (105418506124782) box13174_8_gram4 box13174_8_gram5
private theorem box13174_8_gram3_checked : box13174_8_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box13174_8_gram3_run box13174_8_gram3_left_eq box13174_8_gram3_right_eq box13174_8_gram4_checked box13174_8_gram5_checked

def box13174_8_gram1 : Tree 12 := .split 0 0x0 5 10 (87150922805045) box13174_8_gram2 box13174_8_gram3
private theorem box13174_8_gram1_checked : box13174_8_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_8_gram1_run box13174_8_gram1_left_eq box13174_8_gram1_right_eq box13174_8_gram2_checked box13174_8_gram3_checked

private def box13174_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_8_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba))).map Grid.toRows)
private def box13174_8_gram6_run0 : Option (Grid 12) := box13174_8_gram6_run0Rows.map Grid.ofRows
private theorem box13174_8_gram6_run0_eq : (box13174_8_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba)) = box13174_8_gram6_run0 := by decide +kernel

private theorem box13174_8_gram6_run : box13174_8_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba) = box13174_8_gram6_run0 :=
  box13174_8_gram6_run0_eq

def box13174_8_gram6 : Tree 12 := .close 4 0xa5b454baa5b454ba
private theorem box13174_8_gram6_checked : box13174_8_gram6.checkToFrom row13174Orientation.signs (fun _ => false) box13174_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_8_gram6_run (by decide +kernel)

def box13174_8_gram0 : Tree 12 := .split 6 0x86b986baa5b850835173a072 5 10 (123686089444520) box13174_8_gram1 box13174_8_gram6
private theorem box13174_8_gram0_checked : box13174_8_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_8_start = true :=
  Tree.checkToFrom_split_eq box13174_8_gram0_run box13174_8_gram0_left_eq box13174_8_gram0_right_eq box13174_8_gram1_checked box13174_8_gram6_checked

def box13174_8 : CoherenceTree 12 := .box box13174_8_gram0

theorem box13174_8_checked : box13174_8.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13174_8_gram0)
    box13174_8_start_eq box13174_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
