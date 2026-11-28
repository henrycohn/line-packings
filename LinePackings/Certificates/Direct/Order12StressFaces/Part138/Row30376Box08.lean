module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30376_8_start : Option (Grid 12) := box30376_8_startRows.map Grid.ofRows
private theorem box30376_8_start_eq : (some (angleStart row30376Pattern row30376Cuts (207482242207841, 207851678114774))) = box30376_8_start := by decide +kernel

private def box30376_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_start.bind (run row30376Orientation.signs 16 0x608232a032867083a0638063608263877286806363a872a870a8a083a0826082))).map Grid.toRows)
private def box30376_8_gram0_run0 : Option (Grid 12) := box30376_8_gram0_run0Rows.map Grid.ofRows
private theorem box30376_8_gram0_run0_eq : (box30376_8_start.bind (run row30376Orientation.signs 16 0x608232a032867083a0638063608263877286806363a872a870a8a083a0826082)) = box30376_8_gram0_run0 := by decide +kernel

private theorem box30376_8_gram0_run : box30376_8_start.bind (run row30376Orientation.signs 16 0x608232a032867083a0638063608263877286806363a872a870a8a083a0826082) = box30376_8_gram0_run0 :=
  box30376_8_gram0_run0_eq

private def box30376_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_8_gram0_run0 0 0 5 6 (89462657680999) false).map Grid.toRows)
private def box30376_8_gram0_left : Option (Grid 12) := box30376_8_gram0_leftRows.map Grid.ofRows
private theorem box30376_8_gram0_left_eq : splitChild? row30376Orientation.signs box30376_8_gram0_run0 0 0 5 6 (89462657680999) false = box30376_8_gram0_left := by decide +kernel

private def box30376_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_8_gram0_run0 0 0 5 6 (89462657680999) true).map Grid.toRows)
private def box30376_8_gram0_right : Option (Grid 12) := box30376_8_gram0_rightRows.map Grid.ofRows
private theorem box30376_8_gram0_right_eq : splitChild? row30376Orientation.signs box30376_8_gram0_run0 0 0 5 6 (89462657680999) true = box30376_8_gram0_right := by decide +kernel

private def box30376_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram0_left.bind (run row30376Orientation.signs 1 0x5386))).map Grid.toRows)
private def box30376_8_gram1_run0 : Option (Grid 12) := box30376_8_gram1_run0Rows.map Grid.ofRows
private theorem box30376_8_gram1_run0_eq : (box30376_8_gram0_left.bind (run row30376Orientation.signs 1 0x5386)) = box30376_8_gram1_run0 := by decide +kernel

private theorem box30376_8_gram1_run : box30376_8_gram0_left.bind (run row30376Orientation.signs 1 0x5386) = box30376_8_gram1_run0 :=
  box30376_8_gram1_run0_eq

private def box30376_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_8_gram1_run0 0 0 5 6 (56934188272624) false).map Grid.toRows)
private def box30376_8_gram1_left : Option (Grid 12) := box30376_8_gram1_leftRows.map Grid.ofRows
private theorem box30376_8_gram1_left_eq : splitChild? row30376Orientation.signs box30376_8_gram1_run0 0 0 5 6 (56934188272624) false = box30376_8_gram1_left := by decide +kernel

private def box30376_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_8_gram1_run0 0 0 5 6 (56934188272624) true).map Grid.toRows)
private def box30376_8_gram1_right : Option (Grid 12) := box30376_8_gram1_rightRows.map Grid.ofRows
private theorem box30376_8_gram1_right_eq : splitChild? row30376Orientation.signs box30376_8_gram1_run0 0 0 5 6 (56934188272624) true = box30376_8_gram1_right := by decide +kernel

private def box30376_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_8_gram2_run0 : Option (Grid 12) := box30376_8_gram2_run0Rows.map Grid.ofRows
private theorem box30376_8_gram2_run0_eq : (box30376_8_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_8_gram2_run0 := by decide +kernel

private theorem box30376_8_gram2_run : box30376_8_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_8_gram2_run0 :=
  box30376_8_gram2_run0_eq

def box30376_8_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_8_gram2_checked : box30376_8_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_8_gram2_run (by decide +kernel)

private def box30376_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram1_right.bind (run row30376Orientation.signs 29 0xb0a4b0524051504140bab49754975073a06370639753b0a2608295b782b5ba85b8659753b862b05275a850a895b7a58675865386b2658265a563))).map Grid.toRows)
private def box30376_8_gram3_run0 : Option (Grid 12) := box30376_8_gram3_run0Rows.map Grid.ofRows
private theorem box30376_8_gram3_run0_eq : (box30376_8_gram1_right.bind (run row30376Orientation.signs 29 0xb0a4b0524051504140bab49754975073a06370639753b0a2608295b782b5ba85b8659753b862b05275a850a895b7a58675865386b2658265a563)) = box30376_8_gram3_run0 := by decide +kernel

private theorem box30376_8_gram3_run : box30376_8_gram1_right.bind (run row30376Orientation.signs 29 0xb0a4b0524051504140bab49754975073a06370639753b0a2608295b782b5ba85b8659753b862b05275a850a895b7a58675865386b2658265a563) = box30376_8_gram3_run0 :=
  box30376_8_gram3_run0_eq

def box30376_8_gram3 : Tree 12 := .close 29 0xb0a4b0524051504140bab49754975073a06370639753b0a2608295b782b5ba85b8659753b862b05275a850a895b7a58675865386b2658265a563
private theorem box30376_8_gram3_checked : box30376_8_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box30376_8_gram3_run (by decide +kernel)

def box30376_8_gram1 : Tree 12 := .split 1 0x5386 5 6 (56934188272624) box30376_8_gram2 box30376_8_gram3
private theorem box30376_8_gram1_checked : box30376_8_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_8_gram1_run box30376_8_gram1_left_eq box30376_8_gram1_right_eq box30376_8_gram2_checked box30376_8_gram3_checked

private def box30376_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram0_right.bind (run row30376Orientation.signs 9 0x316565835362615221506583536250626583))).map Grid.toRows)
private def box30376_8_gram4_run0 : Option (Grid 12) := box30376_8_gram4_run0Rows.map Grid.ofRows
private theorem box30376_8_gram4_run0_eq : (box30376_8_gram0_right.bind (run row30376Orientation.signs 9 0x316565835362615221506583536250626583)) = box30376_8_gram4_run0 := by decide +kernel

private theorem box30376_8_gram4_run : box30376_8_gram0_right.bind (run row30376Orientation.signs 9 0x316565835362615221506583536250626583) = box30376_8_gram4_run0 :=
  box30376_8_gram4_run0_eq

private def box30376_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_8_gram4_run0 0 0 5 6 (118548992478980) false).map Grid.toRows)
private def box30376_8_gram4_left : Option (Grid 12) := box30376_8_gram4_leftRows.map Grid.ofRows
private theorem box30376_8_gram4_left_eq : splitChild? row30376Orientation.signs box30376_8_gram4_run0 0 0 5 6 (118548992478980) false = box30376_8_gram4_left := by decide +kernel

private def box30376_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_8_gram4_run0 0 0 5 6 (118548992478980) true).map Grid.toRows)
private def box30376_8_gram4_right : Option (Grid 12) := box30376_8_gram4_rightRows.map Grid.ofRows
private theorem box30376_8_gram4_right_eq : splitChild? row30376Orientation.signs box30376_8_gram4_run0 0 0 5 6 (118548992478980) true = box30376_8_gram4_right := by decide +kernel

private def box30376_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram4_left.bind (run row30376Orientation.signs 21 0xb47171202150b062506270a35073a06360827586a276756380636082b86253867286b265826571656152))).map Grid.toRows)
private def box30376_8_gram5_run0 : Option (Grid 12) := box30376_8_gram5_run0Rows.map Grid.ofRows
private theorem box30376_8_gram5_run0_eq : (box30376_8_gram4_left.bind (run row30376Orientation.signs 21 0xb47171202150b062506270a35073a06360827586a276756380636082b86253867286b265826571656152)) = box30376_8_gram5_run0 := by decide +kernel

private theorem box30376_8_gram5_run : box30376_8_gram4_left.bind (run row30376Orientation.signs 21 0xb47171202150b062506270a35073a06360827586a276756380636082b86253867286b265826571656152) = box30376_8_gram5_run0 :=
  box30376_8_gram5_run0_eq

private def box30376_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_8_gram5_run0 0 0 5 6 (104005825079989) false).map Grid.toRows)
private def box30376_8_gram5_left : Option (Grid 12) := box30376_8_gram5_leftRows.map Grid.ofRows
private theorem box30376_8_gram5_left_eq : splitChild? row30376Orientation.signs box30376_8_gram5_run0 0 0 5 6 (104005825079989) false = box30376_8_gram5_left := by decide +kernel

private def box30376_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_8_gram5_run0 0 0 5 6 (104005825079989) true).map Grid.toRows)
private def box30376_8_gram5_right : Option (Grid 12) := box30376_8_gram5_rightRows.map Grid.ofRows
private theorem box30376_8_gram5_right_eq : splitChild? row30376Orientation.signs box30376_8_gram5_run0 0 0 5 6 (104005825079989) true = box30376_8_gram5_right := by decide +kernel

private def box30376_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram5_left.bind (run row30376Orientation.signs 32 0x917591a4a154715454a3a953975343a2a152a1325471423171203120421040ba43b975a895b754b7b497ba86a58675865386a2867286328682b5b865b765b365b2657165a5636152))).map Grid.toRows)
private def box30376_8_gram6_run0 : Option (Grid 12) := box30376_8_gram6_run0Rows.map Grid.ofRows
private theorem box30376_8_gram6_run0_eq : (box30376_8_gram5_left.bind (run row30376Orientation.signs 32 0x917591a4a154715454a3a953975343a2a152a1325471423171203120421040ba43b975a895b754b7b497ba86a58675865386a2867286328682b5b865b765b365b2657165a5636152)) = box30376_8_gram6_run0 := by decide +kernel

private def box30376_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram6_run0.bind (run row30376Orientation.signs 4 0x917591a4a1547154))).map Grid.toRows)
private def box30376_8_gram6_run32 : Option (Grid 12) := box30376_8_gram6_run32Rows.map Grid.ofRows
private theorem box30376_8_gram6_run32_eq : (box30376_8_gram6_run0.bind (run row30376Orientation.signs 4 0x917591a4a1547154)) = box30376_8_gram6_run32 := by decide +kernel

private theorem box30376_8_gram6_run : box30376_8_gram5_left.bind (run row30376Orientation.signs 36 0x917591a4a154715454a3a953975343a2a152a1325471423171203120421040ba43b975a895b754b7b497ba86a58675865386a2867286328682b5b865b765b365b2657165a5636152) = box30376_8_gram6_run32 :=
  run_from_eq row30376Orientation.signs 32 4 0x917591a4a154715454a3a953975343a2a152a1325471423171203120421040ba43b975a895b754b7b497ba86a58675865386a2867286328682b5b865b765b365b2657165a5636152 box30376_8_gram6_run0_eq (box30376_8_gram6_run32_eq)

def box30376_8_gram6 : Tree 12 := .close 36 0x917591a4a154715454a3a953975343a2a152a1325471423171203120421040ba43b975a895b754b7b497ba86a58675865386a2867286328682b5b865b765b365b2657165a5636152
private theorem box30376_8_gram6_checked : box30376_8_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box30376_8_gram6_run (by decide +kernel)

private def box30376_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram5_right.bind (run row30376Orientation.signs 8 0x316464a343b9b375b365316553626152))).map Grid.toRows)
private def box30376_8_gram7_run0 : Option (Grid 12) := box30376_8_gram7_run0Rows.map Grid.ofRows
private theorem box30376_8_gram7_run0_eq : (box30376_8_gram5_right.bind (run row30376Orientation.signs 8 0x316464a343b9b375b365316553626152)) = box30376_8_gram7_run0 := by decide +kernel

private theorem box30376_8_gram7_run : box30376_8_gram5_right.bind (run row30376Orientation.signs 8 0x316464a343b9b375b365316553626152) = box30376_8_gram7_run0 :=
  box30376_8_gram7_run0_eq

def box30376_8_gram7 : Tree 12 := .close 8 0x316464a343b9b375b365316553626152
private theorem box30376_8_gram7_checked : box30376_8_gram7.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box30376_8_gram7_run (by decide +kernel)

def box30376_8_gram5 : Tree 12 := .split 21 0xb47171202150b062506270a35073a06360827586a276756380636082b86253867286b265826571656152 5 6 (104005825079989) box30376_8_gram6 box30376_8_gram7
private theorem box30376_8_gram5_checked : box30376_8_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box30376_8_gram5_run box30376_8_gram5_left_eq box30376_8_gram5_right_eq box30376_8_gram6_checked box30376_8_gram7_checked

private def box30376_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_8_gram4_right.bind (run row30376Orientation.signs 28 0x319696b595a491a4a194a5836583a163a95361525471536195b791b7a5865386718631866185816571656583816371636153756253626152))).map Grid.toRows)
private def box30376_8_gram8_run0 : Option (Grid 12) := box30376_8_gram8_run0Rows.map Grid.ofRows
private theorem box30376_8_gram8_run0_eq : (box30376_8_gram4_right.bind (run row30376Orientation.signs 28 0x319696b595a491a4a194a5836583a163a95361525471536195b791b7a5865386718631866185816571656583816371636153756253626152)) = box30376_8_gram8_run0 := by decide +kernel

private theorem box30376_8_gram8_run : box30376_8_gram4_right.bind (run row30376Orientation.signs 28 0x319696b595a491a4a194a5836583a163a95361525471536195b791b7a5865386718631866185816571656583816371636153756253626152) = box30376_8_gram8_run0 :=
  box30376_8_gram8_run0_eq

def box30376_8_gram8 : Tree 12 := .close 28 0x319696b595a491a4a194a5836583a163a95361525471536195b791b7a5865386718631866185816571656583816371636153756253626152
private theorem box30376_8_gram8_checked : box30376_8_gram8.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box30376_8_gram8_run (by decide +kernel)

def box30376_8_gram4 : Tree 12 := .split 9 0x316565835362615221506583536250626583 5 6 (118548992478980) box30376_8_gram5 box30376_8_gram8
private theorem box30376_8_gram4_checked : box30376_8_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_8_gram4_run box30376_8_gram4_left_eq box30376_8_gram4_right_eq box30376_8_gram5_checked box30376_8_gram8_checked

def box30376_8_gram0 : Tree 12 := .split 16 0x608232a032867083a0638063608263877286806363a872a870a8a083a0826082 5 6 (89462657680999) box30376_8_gram1 box30376_8_gram4
private theorem box30376_8_gram0_checked : box30376_8_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_8_start = true :=
  Tree.checkToFrom_split_eq box30376_8_gram0_run box30376_8_gram0_left_eq box30376_8_gram0_right_eq box30376_8_gram1_checked box30376_8_gram4_checked

def box30376_8 : CoherenceTree 12 := .box box30376_8_gram0

theorem box30376_8_checked : box30376_8.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30376_8_gram0)
    box30376_8_start_eq box30376_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
