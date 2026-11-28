module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9477 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9477_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9477Pattern row9477Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box9477_5_start : Option (Grid 12) := box9477_5_startRows.map Grid.ofRows
private theorem box9477_5_start_eq : (some (angleStart row9477Pattern row9477Cuts (208590549928640, 208959985835573))) = box9477_5_start := by decide +kernel

private def box9477_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_start.bind (run row9477Orientation.signs 32 0x86baa6b840314380431086baa6b840314380431086baa6b840314380431086ba403143804310403143804310a6b84031438043104031438086a4604240212140))).map Grid.toRows)
private def box9477_5_gram0_run0 : Option (Grid 12) := box9477_5_gram0_run0Rows.map Grid.ofRows
private theorem box9477_5_gram0_run0_eq : (box9477_5_start.bind (run row9477Orientation.signs 32 0x86baa6b840314380431086baa6b840314380431086baa6b840314380431086ba403143804310403143804310a6b84031438043104031438086a4604240212140)) = box9477_5_gram0_run0 := by decide +kernel

private theorem box9477_5_gram0_run : box9477_5_start.bind (run row9477Orientation.signs 32 0x86baa6b840314380431086baa6b840314380431086baa6b840314380431086ba403143804310403143804310a6b84031438043104031438086a4604240212140) = box9477_5_gram0_run0 :=
  box9477_5_gram0_run0_eq

private def box9477_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_5_gram0_run0 0 0 4 7 (-129243339968223) false).map Grid.toRows)
private def box9477_5_gram0_left : Option (Grid 12) := box9477_5_gram0_leftRows.map Grid.ofRows
private theorem box9477_5_gram0_left_eq : splitChild? row9477Orientation.signs box9477_5_gram0_run0 0 0 4 7 (-129243339968223) false = box9477_5_gram0_left := by decide +kernel

private def box9477_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_5_gram0_run0 0 0 4 7 (-129243339968223) true).map Grid.toRows)
private def box9477_5_gram0_right : Option (Grid 12) := box9477_5_gram0_rightRows.map Grid.ofRows
private theorem box9477_5_gram0_right_eq : splitChild? row9477Orientation.signs box9477_5_gram0_run0 0 0 4 7 (-129243339968223) true = box9477_5_gram0_right := by decide +kernel

private def box9477_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_gram0_left.bind (run row9477Orientation.signs 32 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031438082402130321086baa6b882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b284b172864272614031438082402130321086baa6b8729882b621b6b2438231403143802130321086baa6b821b6b184b243874180314031438032402140321086baa6b8b487817443718241403143804310))).map Grid.toRows)
private def box9477_5_gram1_run0 : Option (Grid 12) := box9477_5_gram1_run0Rows.map Grid.ofRows
private theorem box9477_5_gram1_run0_eq : (box9477_5_gram0_left.bind (run row9477Orientation.signs 32 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031438082402130321086baa6b882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b284b172864272614031438082402130321086baa6b8729882b621b6b2438231403143802130321086baa6b821b6b184b243874180314031438032402140321086baa6b8b487817443718241403143804310)) = box9477_5_gram1_run0 := by decide +kernel

private def box9477_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_gram1_run0.bind (run row9477Orientation.signs 32 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031438082402130321086baa6b882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b284b1728642726140314380824021303210))).map Grid.toRows)
private def box9477_5_gram1_run32 : Option (Grid 12) := box9477_5_gram1_run32Rows.map Grid.ofRows
private theorem box9477_5_gram1_run32_eq : (box9477_5_gram1_run0.bind (run row9477Orientation.signs 32 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031438082402130321086baa6b882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b284b1728642726140314380824021303210)) = box9477_5_gram1_run32 := by decide +kernel

private def box9477_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_gram1_run32.bind (run row9477Orientation.signs 32 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031))).map Grid.toRows)
private def box9477_5_gram1_run64 : Option (Grid 12) := box9477_5_gram1_run64Rows.map Grid.ofRows
private theorem box9477_5_gram1_run64_eq : (box9477_5_gram1_run32.bind (run row9477Orientation.signs 32 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031)) = box9477_5_gram1_run64 := by decide +kernel

private def box9477_5_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_gram1_run64.bind (run row9477Orientation.signs 30 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642))).map Grid.toRows)
private def box9477_5_gram1_run96 : Option (Grid 12) := box9477_5_gram1_run96Rows.map Grid.ofRows
private theorem box9477_5_gram1_run96_eq : (box9477_5_gram1_run64.bind (run row9477Orientation.signs 30 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642)) = box9477_5_gram1_run96 := by decide +kernel

private theorem box9477_5_gram1_run : box9477_5_gram0_left.bind (run row9477Orientation.signs 126 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031438082402130321086baa6b882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b284b172864272614031438082402130321086baa6b8729882b621b6b2438231403143802130321086baa6b821b6b184b243874180314031438032402140321086baa6b8b487817443718241403143804310) = box9477_5_gram1_run96 :=
  run_from_eq row9477Orientation.signs 32 94 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031438082402130321086baa6b882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b284b172864272614031438082402130321086baa6b8729882b621b6b2438231403143802130321086baa6b821b6b184b243874180314031438032402140321086baa6b8b487817443718241403143804310 box9477_5_gram1_run0_eq (run_from_eq row9477Orientation.signs 32 62 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031438082402130321086baa6b882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b284b1728642726140314380824021303210 box9477_5_gram1_run32_eq (run_from_eq row9477Orientation.signs 32 30 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031 box9477_5_gram1_run64_eq (box9477_5_gram1_run96_eq)))

def box9477_5_gram1 : Tree 12 := .close 126 0x421040b842b621b6b284b1846184b062864280426042b1326032b48082402130321042b882b642b621b686b4b284b184b084b4802130b084b0628642b4326032321082b621b6b284b1848642b432b1322130321086baa6b882b621b6b284b1848642b43282402130321086baa6b882b621b6b284b1848642b4324031438082402130321086baa6b882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b284b172864272614031438082402130321086baa6b8729882b621b6b2438231403143802130321086baa6b821b6b184b243874180314031438032402140321086baa6b8b487817443718241403143804310
private theorem box9477_5_gram1_checked : box9477_5_gram1.checkToFrom row9477Orientation.signs (fun _ => false) box9477_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box9477_5_gram1_run (by decide +kernel)

private def box9477_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_gram0_right.bind (run row9477Orientation.signs 2 0x32108241))).map Grid.toRows)
private def box9477_5_gram2_run0 : Option (Grid 12) := box9477_5_gram2_run0Rows.map Grid.ofRows
private theorem box9477_5_gram2_run0_eq : (box9477_5_gram0_right.bind (run row9477Orientation.signs 2 0x32108241)) = box9477_5_gram2_run0 := by decide +kernel

private theorem box9477_5_gram2_run : box9477_5_gram0_right.bind (run row9477Orientation.signs 2 0x32108241) = box9477_5_gram2_run0 :=
  box9477_5_gram2_run0_eq

private def box9477_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_5_gram2_run0 0 0 3 4 (99131393149454) false).map Grid.toRows)
private def box9477_5_gram2_left : Option (Grid 12) := box9477_5_gram2_leftRows.map Grid.ofRows
private theorem box9477_5_gram2_left_eq : splitChild? row9477Orientation.signs box9477_5_gram2_run0 0 0 3 4 (99131393149454) false = box9477_5_gram2_left := by decide +kernel

private def box9477_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_5_gram2_run0 0 0 3 4 (99131393149454) true).map Grid.toRows)
private def box9477_5_gram2_right : Option (Grid 12) := box9477_5_gram2_rightRows.map Grid.ofRows
private theorem box9477_5_gram2_right_eq : splitChild? row9477Orientation.signs box9477_5_gram2_run0 0 0 3 4 (99131393149454) true = box9477_5_gram2_right := by decide +kernel

private def box9477_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_gram2_left.bind (run row9477Orientation.signs 32 0xb083b362b06263428042604242808240321042b882b621b6b284b1846184b0846084b0628642b432824086baa6b882b64276864240314380824086baa6b8729882b68642403143808240324086baa6b882b6b243b43282314031438032402140814340314380))).map Grid.toRows)
private def box9477_5_gram3_run0 : Option (Grid 12) := box9477_5_gram3_run0Rows.map Grid.ofRows
private theorem box9477_5_gram3_run0_eq : (box9477_5_gram2_left.bind (run row9477Orientation.signs 32 0xb083b362b06263428042604242808240321042b882b621b6b284b1846184b0846084b0628642b432824086baa6b882b64276864240314380824086baa6b8729882b68642403143808240324086baa6b882b6b243b43282314031438032402140814340314380)) = box9477_5_gram3_run0 := by decide +kernel

private def box9477_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_gram3_run0.bind (run row9477Orientation.signs 19 0xb083b362b06263428042604242808240321042b882b621b6b284b1846184b0846084b0628642))).map Grid.toRows)
private def box9477_5_gram3_run32 : Option (Grid 12) := box9477_5_gram3_run32Rows.map Grid.ofRows
private theorem box9477_5_gram3_run32_eq : (box9477_5_gram3_run0.bind (run row9477Orientation.signs 19 0xb083b362b06263428042604242808240321042b882b621b6b284b1846184b0846084b0628642)) = box9477_5_gram3_run32 := by decide +kernel

private theorem box9477_5_gram3_run : box9477_5_gram2_left.bind (run row9477Orientation.signs 51 0xb083b362b06263428042604242808240321042b882b621b6b284b1846184b0846084b0628642b432824086baa6b882b64276864240314380824086baa6b8729882b68642403143808240324086baa6b882b6b243b43282314031438032402140814340314380) = box9477_5_gram3_run32 :=
  run_from_eq row9477Orientation.signs 32 19 0xb083b362b06263428042604242808240321042b882b621b6b284b1846184b0846084b0628642b432824086baa6b882b64276864240314380824086baa6b8729882b68642403143808240324086baa6b882b6b243b43282314031438032402140814340314380 box9477_5_gram3_run0_eq (box9477_5_gram3_run32_eq)

def box9477_5_gram3 : Tree 12 := .close 51 0xb083b362b06263428042604242808240321042b882b621b6b284b1846184b0846084b0628642b432824086baa6b882b64276864240314380824086baa6b8729882b68642403143808240324086baa6b882b6b243b43282314031438032402140814340314380
private theorem box9477_5_gram3_checked : box9477_5_gram3.checkToFrom row9477Orientation.signs (fun _ => false) box9477_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box9477_5_gram3_run (by decide +kernel)

private def box9477_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_5_gram2_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031))).map Grid.toRows)
private def box9477_5_gram4_run0 : Option (Grid 12) := box9477_5_gram4_run0Rows.map Grid.ofRows
private theorem box9477_5_gram4_run0_eq : (box9477_5_gram2_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031)) = box9477_5_gram4_run0 := by decide +kernel

private theorem box9477_5_gram4_run : box9477_5_gram2_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031) = box9477_5_gram4_run0 :=
  box9477_5_gram4_run0_eq

def box9477_5_gram4 : Tree 12 := .close 8 0x312032b6b24321436342324043104031
private theorem box9477_5_gram4_checked : box9477_5_gram4.checkToFrom row9477Orientation.signs (fun _ => false) box9477_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box9477_5_gram4_run (by decide +kernel)

def box9477_5_gram2 : Tree 12 := .split 2 0x32108241 3 4 (99131393149454) box9477_5_gram3 box9477_5_gram4
private theorem box9477_5_gram2_checked : box9477_5_gram2.checkToFrom row9477Orientation.signs (fun _ => false) box9477_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box9477_5_gram2_run box9477_5_gram2_left_eq box9477_5_gram2_right_eq box9477_5_gram3_checked box9477_5_gram4_checked

def box9477_5_gram0 : Tree 12 := .split 32 0x86baa6b840314380431086baa6b840314380431086baa6b840314380431086ba403143804310403143804310a6b84031438043104031438086a4604240212140 4 7 (-129243339968223) box9477_5_gram1 box9477_5_gram2
private theorem box9477_5_gram0_checked : box9477_5_gram0.checkToFrom row9477Orientation.signs (fun _ => false) box9477_5_start = true :=
  Tree.checkToFrom_split_eq box9477_5_gram0_run box9477_5_gram0_left_eq box9477_5_gram0_right_eq box9477_5_gram1_checked box9477_5_gram2_checked

def box9477_5 : CoherenceTree 12 := .box box9477_5_gram0

theorem box9477_5_checked : box9477_5.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9477Pattern) (s := row9477Orientation.signs) (cuts := row9477Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box9477_5_gram0)
    box9477_5_start_eq box9477_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
