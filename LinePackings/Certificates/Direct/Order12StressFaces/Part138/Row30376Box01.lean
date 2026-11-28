module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box30376_1_start : Option (Grid 12) := box30376_1_startRows.map Grid.ofRows
private theorem box30376_1_start_eq : (some (angleStart row30376Pattern row30376Cuts (204526754952379, 205265626766245))) = box30376_1_start := by decide +kernel

private def box30376_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_1_start.bind (run row30376Orientation.signs 10 0x638772863286706363a872a895b754b7b497a083))).map Grid.toRows)
private def box30376_1_gram0_run0 : Option (Grid 12) := box30376_1_gram0_run0Rows.map Grid.ofRows
private theorem box30376_1_gram0_run0_eq : (box30376_1_start.bind (run row30376Orientation.signs 10 0x638772863286706363a872a895b754b7b497a083)) = box30376_1_gram0_run0 := by decide +kernel

private theorem box30376_1_gram0_run : box30376_1_start.bind (run row30376Orientation.signs 10 0x638772863286706363a872a895b754b7b497a083) = box30376_1_gram0_run0 :=
  box30376_1_gram0_run0_eq

private def box30376_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_1_gram0_run0 0 0 5 6 (88698531973882) false).map Grid.toRows)
private def box30376_1_gram0_left : Option (Grid 12) := box30376_1_gram0_leftRows.map Grid.ofRows
private theorem box30376_1_gram0_left_eq : splitChild? row30376Orientation.signs box30376_1_gram0_run0 0 0 5 6 (88698531973882) false = box30376_1_gram0_left := by decide +kernel

private def box30376_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_1_gram0_run0 0 0 5 6 (88698531973882) true).map Grid.toRows)
private def box30376_1_gram0_right : Option (Grid 12) := box30376_1_gram0_rightRows.map Grid.ofRows
private theorem box30376_1_gram0_right_eq : splitChild? row30376Orientation.signs box30376_1_gram0_run0 0 0 5 6 (88698531973882) true = box30376_1_gram0_right := by decide +kernel

private def box30376_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_1_gram0_left.bind (run row30376Orientation.signs 22 0xb0a4a063ba536082b0524051504140b7a586b37570a3a563a063806350636082b05253865086b26580636082))).map Grid.toRows)
private def box30376_1_gram1_run0 : Option (Grid 12) := box30376_1_gram1_run0Rows.map Grid.ofRows
private theorem box30376_1_gram1_run0_eq : (box30376_1_gram0_left.bind (run row30376Orientation.signs 22 0xb0a4a063ba536082b0524051504140b7a586b37570a3a563a063806350636082b05253865086b26580636082)) = box30376_1_gram1_run0 := by decide +kernel

private theorem box30376_1_gram1_run : box30376_1_gram0_left.bind (run row30376Orientation.signs 22 0xb0a4a063ba536082b0524051504140b7a586b37570a3a563a063806350636082b05253865086b26580636082) = box30376_1_gram1_run0 :=
  box30376_1_gram1_run0_eq

def box30376_1_gram1 : Tree 12 := .close 22 0xb0a4a063ba536082b0524051504140b7a586b37570a3a563a063806350636082b05253865086b26580636082
private theorem box30376_1_gram1_checked : box30376_1_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box30376_1_gram1_run (by decide +kernel)

private def box30376_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_1_gram0_right.bind (run row30376Orientation.signs 11 0x31206583215360825362538680636082658380636082))).map Grid.toRows)
private def box30376_1_gram2_run0 : Option (Grid 12) := box30376_1_gram2_run0Rows.map Grid.ofRows
private theorem box30376_1_gram2_run0_eq : (box30376_1_gram0_right.bind (run row30376Orientation.signs 11 0x31206583215360825362538680636082658380636082)) = box30376_1_gram2_run0 := by decide +kernel

private theorem box30376_1_gram2_run : box30376_1_gram0_right.bind (run row30376Orientation.signs 11 0x31206583215360825362538680636082658380636082) = box30376_1_gram2_run0 :=
  box30376_1_gram2_run0_eq

private def box30376_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_1_gram2_run0 0 0 5 6 (123627094393402) false).map Grid.toRows)
private def box30376_1_gram2_left : Option (Grid 12) := box30376_1_gram2_leftRows.map Grid.ofRows
private theorem box30376_1_gram2_left_eq : splitChild? row30376Orientation.signs box30376_1_gram2_run0 0 0 5 6 (123627094393402) false = box30376_1_gram2_left := by decide +kernel

private def box30376_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_1_gram2_run0 0 0 5 6 (123627094393402) true).map Grid.toRows)
private def box30376_1_gram2_right : Option (Grid 12) := box30376_1_gram2_rightRows.map Grid.ofRows
private theorem box30376_1_gram2_right_eq : splitChild? row30376Orientation.signs box30376_1_gram2_run0 0 0 5 6 (123627094393402) true = box30376_1_gram2_right := by decide +kernel

private def box30376_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_1_gram2_left.bind (run row30376Orientation.signs 32 0x754171b071b9b07591a470a35073b052a0415041a120a19470a35073a06360824051a0412150a12040ba54979175a1947163a0638063a9536082b05240515041712040ba95b75497ba759175316570a3b093908350737163a063806360826152b052712075a8a586a276b375316570a3a563a163a063806350639853615321536082b36295b77586538672863286b2658265316550626152))).map Grid.toRows)
private def box30376_1_gram3_run0 : Option (Grid 12) := box30376_1_gram3_run0Rows.map Grid.ofRows
private theorem box30376_1_gram3_run0_eq : (box30376_1_gram2_left.bind (run row30376Orientation.signs 32 0x754171b071b9b07591a470a35073b052a0415041a120a19470a35073a06360824051a0412150a12040ba54979175a1947163a0638063a9536082b05240515041712040ba95b75497ba759175316570a3b093908350737163a063806360826152b052712075a8a586a276b375316570a3a563a163a063806350639853615321536082b36295b77586538672863286b2658265316550626152)) = box30376_1_gram3_run0 := by decide +kernel

private def box30376_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_1_gram3_run0.bind (run row30376Orientation.signs 32 0x754171b071b9b07591a470a35073b052a0415041a120a19470a35073a06360824051a0412150a12040ba54979175a1947163a0638063a9536082b05240515041712040ba95b75497ba759175316570a3b093908350737163))).map Grid.toRows)
private def box30376_1_gram3_run32 : Option (Grid 12) := box30376_1_gram3_run32Rows.map Grid.ofRows
private theorem box30376_1_gram3_run32_eq : (box30376_1_gram3_run0.bind (run row30376Orientation.signs 32 0x754171b071b9b07591a470a35073b052a0415041a120a19470a35073a06360824051a0412150a12040ba54979175a1947163a0638063a9536082b05240515041712040ba95b75497ba759175316570a3b093908350737163)) = box30376_1_gram3_run32 := by decide +kernel

private def box30376_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_1_gram3_run32.bind (run row30376Orientation.signs 12 0x754171b071b9b07591a470a35073b052a0415041a120a194))).map Grid.toRows)
private def box30376_1_gram3_run64 : Option (Grid 12) := box30376_1_gram3_run64Rows.map Grid.ofRows
private theorem box30376_1_gram3_run64_eq : (box30376_1_gram3_run32.bind (run row30376Orientation.signs 12 0x754171b071b9b07591a470a35073b052a0415041a120a194)) = box30376_1_gram3_run64 := by decide +kernel

private theorem box30376_1_gram3_run : box30376_1_gram2_left.bind (run row30376Orientation.signs 76 0x754171b071b9b07591a470a35073b052a0415041a120a19470a35073a06360824051a0412150a12040ba54979175a1947163a0638063a9536082b05240515041712040ba95b75497ba759175316570a3b093908350737163a063806360826152b052712075a8a586a276b375316570a3a563a163a063806350639853615321536082b36295b77586538672863286b2658265316550626152) = box30376_1_gram3_run64 :=
  run_from_eq row30376Orientation.signs 32 44 0x754171b071b9b07591a470a35073b052a0415041a120a19470a35073a06360824051a0412150a12040ba54979175a1947163a0638063a9536082b05240515041712040ba95b75497ba759175316570a3b093908350737163a063806360826152b052712075a8a586a276b375316570a3a563a163a063806350639853615321536082b36295b77586538672863286b2658265316550626152 box30376_1_gram3_run0_eq (run_from_eq row30376Orientation.signs 32 12 0x754171b071b9b07591a470a35073b052a0415041a120a19470a35073a06360824051a0412150a12040ba54979175a1947163a0638063a9536082b05240515041712040ba95b75497ba759175316570a3b093908350737163 box30376_1_gram3_run32_eq (box30376_1_gram3_run64_eq))

def box30376_1_gram3 : Tree 12 := .close 76 0x754171b071b9b07591a470a35073b052a0415041a120a19470a35073a06360824051a0412150a12040ba54979175a1947163a0638063a9536082b05240515041712040ba95b75497ba759175316570a3b093908350737163a063806360826152b052712075a8a586a276b375316570a3a563a163a063806350639853615321536082b36295b77586538672863286b2658265316550626152
private theorem box30376_1_gram3_checked : box30376_1_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30376_1_gram3_run (by decide +kernel)

private def box30376_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_1_gram2_right.bind (run row30376Orientation.signs 32 0x31b9318591758165716591a4a1946583a16371636153b362536261523160215095b791b753866185a975b26571656583a5638163716361537562536250626152))).map Grid.toRows)
private def box30376_1_gram4_run0 : Option (Grid 12) := box30376_1_gram4_run0Rows.map Grid.ofRows
private theorem box30376_1_gram4_run0_eq : (box30376_1_gram2_right.bind (run row30376Orientation.signs 32 0x31b9318591758165716591a4a1946583a16371636153b362536261523160215095b791b753866185a975b26571656583a5638163716361537562536250626152)) = box30376_1_gram4_run0 := by decide +kernel

private theorem box30376_1_gram4_run : box30376_1_gram2_right.bind (run row30376Orientation.signs 32 0x31b9318591758165716591a4a1946583a16371636153b362536261523160215095b791b753866185a975b26571656583a5638163716361537562536250626152) = box30376_1_gram4_run0 :=
  box30376_1_gram4_run0_eq

def box30376_1_gram4 : Tree 12 := .close 32 0x31b9318591758165716591a4a1946583a16371636153b362536261523160215095b791b753866185a975b26571656583a5638163716361537562536250626152
private theorem box30376_1_gram4_checked : box30376_1_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30376_1_gram4_run (by decide +kernel)

def box30376_1_gram2 : Tree 12 := .split 11 0x31206583215360825362538680636082658380636082 5 6 (123627094393402) box30376_1_gram3 box30376_1_gram4
private theorem box30376_1_gram2_checked : box30376_1_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_1_gram2_run box30376_1_gram2_left_eq box30376_1_gram2_right_eq box30376_1_gram3_checked box30376_1_gram4_checked

def box30376_1_gram0 : Tree 12 := .split 10 0x638772863286706363a872a895b754b7b497a083 5 6 (88698531973882) box30376_1_gram1 box30376_1_gram2
private theorem box30376_1_gram0_checked : box30376_1_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_1_start = true :=
  Tree.checkToFrom_split_eq box30376_1_gram0_run box30376_1_gram0_left_eq box30376_1_gram0_right_eq box30376_1_gram1_checked box30376_1_gram2_checked

def box30376_1 : CoherenceTree 12 := .box box30376_1_gram0

theorem box30376_1_checked : box30376_1.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box30376_1_gram0)
    box30376_1_start_eq box30376_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
