module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10678_10_start : Option (Grid 12) := box10678_10_startRows.map Grid.ofRows
private theorem box10678_10_start_eq : (some (angleStart row10678Pattern row10678Cuts (207851678114774, 208221114021707))) = box10678_10_start := by decide +kernel

private def box10678_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_start.bind (run row10678Orientation.signs 7 0x2130321021303210213032109083))).map Grid.toRows)
private def box10678_10_gram0_run0 : Option (Grid 12) := box10678_10_gram0_run0Rows.map Grid.ofRows
private theorem box10678_10_gram0_run0_eq : (box10678_10_start.bind (run row10678Orientation.signs 7 0x2130321021303210213032109083)) = box10678_10_gram0_run0 := by decide +kernel

private theorem box10678_10_gram0_run : box10678_10_start.bind (run row10678Orientation.signs 7 0x2130321021303210213032109083) = box10678_10_gram0_run0 :=
  box10678_10_gram0_run0_eq

private def box10678_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_10_gram0_run0 0 0 4 7 (-101517968705587) false).map Grid.toRows)
private def box10678_10_gram0_left : Option (Grid 12) := box10678_10_gram0_leftRows.map Grid.ofRows
private theorem box10678_10_gram0_left_eq : splitChild? row10678Orientation.signs box10678_10_gram0_run0 0 0 4 7 (-101517968705587) false = box10678_10_gram0_left := by decide +kernel

private def box10678_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_10_gram0_run0 0 0 4 7 (-101517968705587) true).map Grid.toRows)
private def box10678_10_gram0_right : Option (Grid 12) := box10678_10_gram0_rightRows.map Grid.ofRows
private theorem box10678_10_gram0_right_eq : splitChild? row10678Orientation.signs box10678_10_gram0_run0 0 0 4 7 (-101517968705587) true = box10678_10_gram0_right := by decide +kernel

private def box10678_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram0_left.bind (run row10678Orientation.signs 10 0x74bab4a774bab4a774bab4a774bab4a774bab4a7))).map Grid.toRows)
private def box10678_10_gram1_run0 : Option (Grid 12) := box10678_10_gram1_run0Rows.map Grid.ofRows
private theorem box10678_10_gram1_run0_eq : (box10678_10_gram0_left.bind (run row10678Orientation.signs 10 0x74bab4a774bab4a774bab4a774bab4a774bab4a7)) = box10678_10_gram1_run0 := by decide +kernel

private theorem box10678_10_gram1_run : box10678_10_gram0_left.bind (run row10678Orientation.signs 10 0x74bab4a774bab4a774bab4a774bab4a774bab4a7) = box10678_10_gram1_run0 :=
  box10678_10_gram1_run0_eq

def box10678_10_gram1 : Tree 12 := .close 10 0x74bab4a774bab4a774bab4a774bab4a774bab4a7
private theorem box10678_10_gram1_checked : box10678_10_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_10_gram1_run (by decide +kernel)

private theorem box10678_10_gram2_run : box10678_10_gram0_right.bind (run row10678Orientation.signs 0 0x0) = box10678_10_gram0_right :=
  run_from_zero row10678Orientation.signs 0 box10678_10_gram0_right

private def box10678_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_10_gram0_right 0 0 3 4 (95921809857761) false).map Grid.toRows)
private def box10678_10_gram2_left : Option (Grid 12) := box10678_10_gram2_leftRows.map Grid.ofRows
private theorem box10678_10_gram2_left_eq : splitChild? row10678Orientation.signs box10678_10_gram0_right 0 0 3 4 (95921809857761) false = box10678_10_gram2_left := by decide +kernel

private def box10678_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_10_gram0_right 0 0 3 4 (95921809857761) true).map Grid.toRows)
private def box10678_10_gram2_right : Option (Grid 12) := box10678_10_gram2_rightRows.map Grid.ofRows
private theorem box10678_10_gram2_right_eq : splitChild? row10678Orientation.signs box10678_10_gram0_right 0 0 3 4 (95921809857761) true = box10678_10_gram2_right := by decide +kernel

private def box10678_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram2_left.bind (run row10678Orientation.signs 9 0x908450434031938453844391918481434391))).map Grid.toRows)
private def box10678_10_gram3_run0 : Option (Grid 12) := box10678_10_gram3_run0Rows.map Grid.ofRows
private theorem box10678_10_gram3_run0_eq : (box10678_10_gram2_left.bind (run row10678Orientation.signs 9 0x908450434031938453844391918481434391)) = box10678_10_gram3_run0 := by decide +kernel

private theorem box10678_10_gram3_run : box10678_10_gram2_left.bind (run row10678Orientation.signs 9 0x908450434031938453844391918481434391) = box10678_10_gram3_run0 :=
  box10678_10_gram3_run0_eq

private def box10678_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_10_gram3_run0 0 0 4 7 (-63506969555343) false).map Grid.toRows)
private def box10678_10_gram3_left : Option (Grid 12) := box10678_10_gram3_leftRows.map Grid.ofRows
private theorem box10678_10_gram3_left_eq : splitChild? row10678Orientation.signs box10678_10_gram3_run0 0 0 4 7 (-63506969555343) false = box10678_10_gram3_left := by decide +kernel

private def box10678_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_10_gram3_run0 0 0 4 7 (-63506969555343) true).map Grid.toRows)
private def box10678_10_gram3_right : Option (Grid 12) := box10678_10_gram3_rightRows.map Grid.ofRows
private theorem box10678_10_gram3_right_eq : splitChild? row10678Orientation.signs box10678_10_gram3_run0 0 0 4 7 (-63506969555343) true = box10678_10_gram3_right := by decide +kernel

private def box10678_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram3_left.bind (run row10678Orientation.signs 32 0x2096609490849062923140313240649843b74296928642868694403164b0b340649843b760b48694b354b054b0435062403164b05340649865b460b486945384649843b78694b354b04364b05340b074b073b340b054b073b0747054b37575b475baa5b4b4a7))).map Grid.toRows)
private def box10678_10_gram4_run0 : Option (Grid 12) := box10678_10_gram4_run0Rows.map Grid.ofRows
private theorem box10678_10_gram4_run0_eq : (box10678_10_gram3_left.bind (run row10678Orientation.signs 32 0x2096609490849062923140313240649843b74296928642868694403164b0b340649843b760b48694b354b054b0435062403164b05340649865b460b486945384649843b78694b354b04364b05340b074b073b340b054b073b0747054b37575b475baa5b4b4a7)) = box10678_10_gram4_run0 := by decide +kernel

private def box10678_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram4_run0.bind (run row10678Orientation.signs 19 0x2096609490849062923140313240649843b74296928642868694403164b0b340649843b760b4))).map Grid.toRows)
private def box10678_10_gram4_run32 : Option (Grid 12) := box10678_10_gram4_run32Rows.map Grid.ofRows
private theorem box10678_10_gram4_run32_eq : (box10678_10_gram4_run0.bind (run row10678Orientation.signs 19 0x2096609490849062923140313240649843b74296928642868694403164b0b340649843b760b4)) = box10678_10_gram4_run32 := by decide +kernel

private theorem box10678_10_gram4_run : box10678_10_gram3_left.bind (run row10678Orientation.signs 51 0x2096609490849062923140313240649843b74296928642868694403164b0b340649843b760b48694b354b054b0435062403164b05340649865b460b486945384649843b78694b354b04364b05340b074b073b340b054b073b0747054b37575b475baa5b4b4a7) = box10678_10_gram4_run32 :=
  run_from_eq row10678Orientation.signs 32 19 0x2096609490849062923140313240649843b74296928642868694403164b0b340649843b760b48694b354b054b0435062403164b05340649865b460b486945384649843b78694b354b04364b05340b074b073b340b054b073b0747054b37575b475baa5b4b4a7 box10678_10_gram4_run0_eq (box10678_10_gram4_run32_eq)

def box10678_10_gram4 : Tree 12 := .close 51 0x2096609490849062923140313240649843b74296928642868694403164b0b340649843b760b48694b354b054b0435062403164b05340649865b460b486945384649843b78694b354b04364b05340b074b073b340b054b073b0747054b37575b475baa5b4b4a7
private theorem box10678_10_gram4_checked : box10678_10_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box10678_10_gram4_run (by decide +kernel)

private def box10678_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043))).map Grid.toRows)
private def box10678_10_gram5_run0 : Option (Grid 12) := box10678_10_gram5_run0Rows.map Grid.ofRows
private theorem box10678_10_gram5_run0_eq : (box10678_10_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043)) = box10678_10_gram5_run0 := by decide +kernel

private theorem box10678_10_gram5_run : box10678_10_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043) = box10678_10_gram5_run0 :=
  box10678_10_gram5_run0_eq

def box10678_10_gram5 : Tree 12 := .close 3 0x907397437043
private theorem box10678_10_gram5_checked : box10678_10_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_10_gram5_run (by decide +kernel)

def box10678_10_gram3 : Tree 12 := .split 9 0x908450434031938453844391918481434391 4 7 (-63506969555343) box10678_10_gram4 box10678_10_gram5
private theorem box10678_10_gram3_checked : box10678_10_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_10_gram3_run box10678_10_gram3_left_eq box10678_10_gram3_right_eq box10678_10_gram4_checked box10678_10_gram5_checked

private def box10678_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram2_right.bind (run row10678Orientation.signs 32 0x75ba6498a5b7b4a7a5407430431075baa5b7908450847054869375baa5b775baa5b7b0a49384a043804340316390a540431075baa5b75084a04380434031a540431075baa5b790845084a04380434031a540431075baa0434031a54043105084a043804340314310a04140314310a183814340314310403143104031))).map Grid.toRows)
private def box10678_10_gram6_run0 : Option (Grid 12) := box10678_10_gram6_run0Rows.map Grid.ofRows
private theorem box10678_10_gram6_run0_eq : (box10678_10_gram2_right.bind (run row10678Orientation.signs 32 0x75ba6498a5b7b4a7a5407430431075baa5b7908450847054869375baa5b775baa5b7b0a49384a043804340316390a540431075baa5b75084a04380434031a540431075baa5b790845084a04380434031a540431075baa0434031a54043105084a043804340314310a04140314310a183814340314310403143104031)) = box10678_10_gram6_run0 := by decide +kernel

private def box10678_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram6_run0.bind (run row10678Orientation.signs 30 0x75ba6498a5b7b4a7a5407430431075baa5b7908450847054869375baa5b775baa5b7b0a49384a043804340316390a540431075baa5b75084a0438043))).map Grid.toRows)
private def box10678_10_gram6_run32 : Option (Grid 12) := box10678_10_gram6_run32Rows.map Grid.ofRows
private theorem box10678_10_gram6_run32_eq : (box10678_10_gram6_run0.bind (run row10678Orientation.signs 30 0x75ba6498a5b7b4a7a5407430431075baa5b7908450847054869375baa5b775baa5b7b0a49384a043804340316390a540431075baa5b75084a0438043)) = box10678_10_gram6_run32 := by decide +kernel

private theorem box10678_10_gram6_run : box10678_10_gram2_right.bind (run row10678Orientation.signs 62 0x75ba6498a5b7b4a7a5407430431075baa5b7908450847054869375baa5b775baa5b7b0a49384a043804340316390a540431075baa5b75084a04380434031a540431075baa5b790845084a04380434031a540431075baa0434031a54043105084a043804340314310a04140314310a183814340314310403143104031) = box10678_10_gram6_run32 :=
  run_from_eq row10678Orientation.signs 32 30 0x75ba6498a5b7b4a7a5407430431075baa5b7908450847054869375baa5b775baa5b7b0a49384a043804340316390a540431075baa5b75084a04380434031a540431075baa5b790845084a04380434031a540431075baa0434031a54043105084a043804340314310a04140314310a183814340314310403143104031 box10678_10_gram6_run0_eq (box10678_10_gram6_run32_eq)

private def box10678_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_10_gram6_run32 0 0 4 7 (-69764024803285) false).map Grid.toRows)
private def box10678_10_gram6_left : Option (Grid 12) := box10678_10_gram6_leftRows.map Grid.ofRows
private theorem box10678_10_gram6_left_eq : splitChild? row10678Orientation.signs box10678_10_gram6_run32 0 0 4 7 (-69764024803285) false = box10678_10_gram6_left := by decide +kernel

private def box10678_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_10_gram6_run32 0 0 4 7 (-69764024803285) true).map Grid.toRows)
private def box10678_10_gram6_right : Option (Grid 12) := box10678_10_gram6_rightRows.map Grid.ofRows
private theorem box10678_10_gram6_right_eq : splitChild? row10678Orientation.signs box10678_10_gram6_run32 0 0 4 7 (-69764024803285) true = box10678_10_gram6_right := by decide +kernel

private def box10678_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram6_left.bind (run row10678Orientation.signs 27 0xb690b94060b9b096b98560b4b9a49084b074b054a943804390629231b84043106498b4a760b49184b074705486938143403163909580))).map Grid.toRows)
private def box10678_10_gram7_run0 : Option (Grid 12) := box10678_10_gram7_run0Rows.map Grid.ofRows
private theorem box10678_10_gram7_run0_eq : (box10678_10_gram6_left.bind (run row10678Orientation.signs 27 0xb690b94060b9b096b98560b4b9a49084b074b054a943804390629231b84043106498b4a760b49184b074705486938143403163909580)) = box10678_10_gram7_run0 := by decide +kernel

private theorem box10678_10_gram7_run : box10678_10_gram6_left.bind (run row10678Orientation.signs 27 0xb690b94060b9b096b98560b4b9a49084b074b054a943804390629231b84043106498b4a760b49184b074705486938143403163909580) = box10678_10_gram7_run0 :=
  box10678_10_gram7_run0_eq

def box10678_10_gram7 : Tree 12 := .close 27 0xb690b94060b9b096b98560b4b9a49084b074b054a943804390629231b84043106498b4a760b49184b074705486938143403163909580
private theorem box10678_10_gram7_checked : box10678_10_gram7.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box10678_10_gram7_run (by decide +kernel)

private def box10678_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_10_gram6_right.bind (run row10678Orientation.signs 2 0x70547043))).map Grid.toRows)
private def box10678_10_gram8_run0 : Option (Grid 12) := box10678_10_gram8_run0Rows.map Grid.ofRows
private theorem box10678_10_gram8_run0_eq : (box10678_10_gram6_right.bind (run row10678Orientation.signs 2 0x70547043)) = box10678_10_gram8_run0 := by decide +kernel

private theorem box10678_10_gram8_run : box10678_10_gram6_right.bind (run row10678Orientation.signs 2 0x70547043) = box10678_10_gram8_run0 :=
  box10678_10_gram8_run0_eq

def box10678_10_gram8 : Tree 12 := .close 2 0x70547043
private theorem box10678_10_gram8_checked : box10678_10_gram8.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box10678_10_gram8_run (by decide +kernel)

def box10678_10_gram6 : Tree 12 := .split 62 0x75ba6498a5b7b4a7a5407430431075baa5b7908450847054869375baa5b775baa5b7b0a49384a043804340316390a540431075baa5b75084a04380434031a540431075baa5b790845084a04380434031a540431075baa0434031a54043105084a043804340314310a04140314310a183814340314310403143104031 4 7 (-69764024803285) box10678_10_gram7 box10678_10_gram8
private theorem box10678_10_gram6_checked : box10678_10_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box10678_10_gram6_run box10678_10_gram6_left_eq box10678_10_gram6_right_eq box10678_10_gram7_checked box10678_10_gram8_checked

def box10678_10_gram2 : Tree 12 := .split 0 0x0 3 4 (95921809857761) box10678_10_gram3 box10678_10_gram6
private theorem box10678_10_gram2_checked : box10678_10_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_10_gram2_run box10678_10_gram2_left_eq box10678_10_gram2_right_eq box10678_10_gram3_checked box10678_10_gram6_checked

def box10678_10_gram0 : Tree 12 := .split 7 0x2130321021303210213032109083 4 7 (-101517968705587) box10678_10_gram1 box10678_10_gram2
private theorem box10678_10_gram0_checked : box10678_10_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_10_start = true :=
  Tree.checkToFrom_split_eq box10678_10_gram0_run box10678_10_gram0_left_eq box10678_10_gram0_right_eq box10678_10_gram1_checked box10678_10_gram2_checked

def box10678_10 : CoherenceTree 12 := .box box10678_10_gram0

theorem box10678_10_checked : box10678_10.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10678_10_gram0)
    box10678_10_start_eq box10678_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
