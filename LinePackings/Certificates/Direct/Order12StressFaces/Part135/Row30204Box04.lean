module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30204_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30204_4_start : Option (Grid 12) := box30204_4_startRows.map Grid.ofRows
private theorem box30204_4_start_eq : (some (angleStart row30204Pattern row30204Cuts (205635062673177, 206004498580110))) = box30204_4_start := by decide +kernel

private def box30204_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_start.bind (run row30204Orientation.signs 13 0xb69481b9b4a8b498a8949864a3974397219798a682a642a66194))).map Grid.toRows)
private def box30204_4_gram0_run0 : Option (Grid 12) := box30204_4_gram0_run0Rows.map Grid.ofRows
private theorem box30204_4_gram0_run0_eq : (box30204_4_start.bind (run row30204Orientation.signs 13 0xb69481b9b4a8b498a8949864a3974397219798a682a642a66194)) = box30204_4_gram0_run0 := by decide +kernel

private theorem box30204_4_gram0_run : box30204_4_start.bind (run row30204Orientation.signs 13 0xb69481b9b4a8b498a8949864a3974397219798a682a642a66194) = box30204_4_gram0_run0 :=
  box30204_4_gram0_run0_eq

private def box30204_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_4_gram0_run0 0 0 3 4 (81613069584240) false).map Grid.toRows)
private def box30204_4_gram0_left : Option (Grid 12) := box30204_4_gram0_leftRows.map Grid.ofRows
private theorem box30204_4_gram0_left_eq : splitChild? row30204Orientation.signs box30204_4_gram0_run0 0 0 3 4 (81613069584240) false = box30204_4_gram0_left := by decide +kernel

private def box30204_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_4_gram0_run0 0 0 3 4 (81613069584240) true).map Grid.toRows)
private def box30204_4_gram0_right : Option (Grid 12) := box30204_4_gram0_rightRows.map Grid.ofRows
private theorem box30204_4_gram0_right_eq : splitChild? row30204Orientation.signs box30204_4_gram0_run0 0 0 3 4 (81613069584240) true = box30204_4_gram0_right := by decide +kernel

private def box30204_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram0_left.bind (run row30204Orientation.signs 5 0x6072769393a6a364a394))).map Grid.toRows)
private def box30204_4_gram1_run0 : Option (Grid 12) := box30204_4_gram1_run0Rows.map Grid.ofRows
private theorem box30204_4_gram1_run0_eq : (box30204_4_gram0_left.bind (run row30204Orientation.signs 5 0x6072769393a6a364a394)) = box30204_4_gram1_run0 := by decide +kernel

private theorem box30204_4_gram1_run : box30204_4_gram0_left.bind (run row30204Orientation.signs 5 0x6072769393a6a364a394) = box30204_4_gram1_run0 :=
  box30204_4_gram1_run0_eq

private def box30204_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_4_gram1_run0 0 0 3 4 (50298311910963) false).map Grid.toRows)
private def box30204_4_gram1_left : Option (Grid 12) := box30204_4_gram1_leftRows.map Grid.ofRows
private theorem box30204_4_gram1_left_eq : splitChild? row30204Orientation.signs box30204_4_gram1_run0 0 0 3 4 (50298311910963) false = box30204_4_gram1_left := by decide +kernel

private def box30204_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_4_gram1_run0 0 0 3 4 (50298311910963) true).map Grid.toRows)
private def box30204_4_gram1_right : Option (Grid 12) := box30204_4_gram1_rightRows.map Grid.ofRows
private theorem box30204_4_gram1_right_eq : splitChild? row30204Orientation.signs box30204_4_gram1_run0 0 0 3 4 (50298311910963) true = box30204_4_gram1_right := by decide +kernel

private def box30204_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram1_left.bind (run row30204Orientation.signs 32 0x643242312130312032a7a2969264326421434210928440638243604360b140318230613031204210b0a83264b083614321438043a0724072b391403142303120219774a6926476a37193a0834263a0634031312032a793a6a364))).map Grid.toRows)
private def box30204_4_gram2_run0 : Option (Grid 12) := box30204_4_gram2_run0Rows.map Grid.ofRows
private theorem box30204_4_gram2_run0_eq : (box30204_4_gram1_left.bind (run row30204Orientation.signs 32 0x643242312130312032a7a2969264326421434210928440638243604360b140318230613031204210b0a83264b083614321438043a0724072b391403142303120219774a6926476a37193a0834263a0634031312032a793a6a364)) = box30204_4_gram2_run0 := by decide +kernel

private def box30204_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram2_run0.bind (run row30204Orientation.signs 13 0x643242312130312032a7a2969264326421434210928440638243))).map Grid.toRows)
private def box30204_4_gram2_run32 : Option (Grid 12) := box30204_4_gram2_run32Rows.map Grid.ofRows
private theorem box30204_4_gram2_run32_eq : (box30204_4_gram2_run0.bind (run row30204Orientation.signs 13 0x643242312130312032a7a2969264326421434210928440638243)) = box30204_4_gram2_run32 := by decide +kernel

private theorem box30204_4_gram2_run : box30204_4_gram1_left.bind (run row30204Orientation.signs 45 0x643242312130312032a7a2969264326421434210928440638243604360b140318230613031204210b0a83264b083614321438043a0724072b391403142303120219774a6926476a37193a0834263a0634031312032a793a6a364) = box30204_4_gram2_run32 :=
  run_from_eq row30204Orientation.signs 32 13 0x643242312130312032a7a2969264326421434210928440638243604360b140318230613031204210b0a83264b083614321438043a0724072b391403142303120219774a6926476a37193a0834263a0634031312032a793a6a364 box30204_4_gram2_run0_eq (box30204_4_gram2_run32_eq)

def box30204_4_gram2 : Tree 12 := .close 45 0x643242312130312032a7a2969264326421434210928440638243604360b140318230613031204210b0a83264b083614321438043a0724072b391403142303120219774a6926476a37193a0834263a0634031312032a793a6a364
private theorem box30204_4_gram2_checked : box30204_4_gram2.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30204_4_gram2_run (by decide +kernel)

private def box30204_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram1_right.bind (run row30204Orientation.signs 12 0x31202197618474937193312081b932a793a69864a3648643))).map Grid.toRows)
private def box30204_4_gram3_run0 : Option (Grid 12) := box30204_4_gram3_run0Rows.map Grid.ofRows
private theorem box30204_4_gram3_run0_eq : (box30204_4_gram1_right.bind (run row30204Orientation.signs 12 0x31202197618474937193312081b932a793a69864a3648643)) = box30204_4_gram3_run0 := by decide +kernel

private theorem box30204_4_gram3_run : box30204_4_gram1_right.bind (run row30204Orientation.signs 12 0x31202197618474937193312081b932a793a69864a3648643) = box30204_4_gram3_run0 :=
  box30204_4_gram3_run0_eq

private def box30204_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_4_gram3_run0 0 0 3 4 (65955690747601) false).map Grid.toRows)
private def box30204_4_gram3_left : Option (Grid 12) := box30204_4_gram3_leftRows.map Grid.ofRows
private theorem box30204_4_gram3_left_eq : splitChild? row30204Orientation.signs box30204_4_gram3_run0 0 0 3 4 (65955690747601) false = box30204_4_gram3_left := by decide +kernel

private def box30204_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_4_gram3_run0 0 0 3 4 (65955690747601) true).map Grid.toRows)
private def box30204_4_gram3_right : Option (Grid 12) := box30204_4_gram3_rightRows.map Grid.ofRows
private theorem box30204_4_gram3_right_eq : splitChild? row30204Orientation.signs box30204_4_gram3_run0 0 0 3 4 (65955690747601) true = box30204_4_gram3_right := by decide +kernel

private def box30204_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram3_left.bind (run row30204Orientation.signs 32 0x613031202186618431848143614360818230312082ba81b9b2a891846184326481436143214382304230312081b921979184926497a371934263914381438043407240314230312021ba81b932a793a69864a364a164864361434031))).map Grid.toRows)
private def box30204_4_gram4_run0 : Option (Grid 12) := box30204_4_gram4_run0Rows.map Grid.ofRows
private theorem box30204_4_gram4_run0_eq : (box30204_4_gram3_left.bind (run row30204Orientation.signs 32 0x613031202186618431848143614360818230312082ba81b9b2a891846184326481436143214382304230312081b921979184926497a371934263914381438043407240314230312021ba81b932a793a69864a364a164864361434031)) = box30204_4_gram4_run0 := by decide +kernel

private def box30204_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram4_run0.bind (run row30204Orientation.signs 14 0x613031202186618431848143614360818230312082ba81b9b2a89184))).map Grid.toRows)
private def box30204_4_gram4_run32 : Option (Grid 12) := box30204_4_gram4_run32Rows.map Grid.ofRows
private theorem box30204_4_gram4_run32_eq : (box30204_4_gram4_run0.bind (run row30204Orientation.signs 14 0x613031202186618431848143614360818230312082ba81b9b2a89184)) = box30204_4_gram4_run32 := by decide +kernel

private theorem box30204_4_gram4_run : box30204_4_gram3_left.bind (run row30204Orientation.signs 46 0x613031202186618431848143614360818230312082ba81b9b2a891846184326481436143214382304230312081b921979184926497a371934263914381438043407240314230312021ba81b932a793a69864a364a164864361434031) = box30204_4_gram4_run32 :=
  run_from_eq row30204Orientation.signs 32 14 0x613031202186618431848143614360818230312082ba81b9b2a891846184326481436143214382304230312081b921979184926497a371934263914381438043407240314230312021ba81b932a793a69864a364a164864361434031 box30204_4_gram4_run0_eq (box30204_4_gram4_run32_eq)

def box30204_4_gram4 : Tree 12 := .close 46 0x613031202186618431848143614360818230312082ba81b9b2a891846184326481436143214382304230312081b921979184926497a371934263914381438043407240314230312021ba81b932a793a69864a364a164864361434031
private theorem box30204_4_gram4_checked : box30204_4_gram4.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30204_4_gram4_run (by decide +kernel)

private def box30204_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram3_right.bind (run row30204Orientation.signs 28 0x3241432121303120321021bab2a84286a1b431b4ba94a164823082bab4a8b3a8ba98b49832a7b3846184a8649864a3648643804340724230))).map Grid.toRows)
private def box30204_4_gram5_run0 : Option (Grid 12) := box30204_4_gram5_run0Rows.map Grid.ofRows
private theorem box30204_4_gram5_run0_eq : (box30204_4_gram3_right.bind (run row30204Orientation.signs 28 0x3241432121303120321021bab2a84286a1b431b4ba94a164823082bab4a8b3a8ba98b49832a7b3846184a8649864a3648643804340724230)) = box30204_4_gram5_run0 := by decide +kernel

private theorem box30204_4_gram5_run : box30204_4_gram3_right.bind (run row30204Orientation.signs 28 0x3241432121303120321021bab2a84286a1b431b4ba94a164823082bab4a8b3a8ba98b49832a7b3846184a8649864a3648643804340724230) = box30204_4_gram5_run0 :=
  box30204_4_gram5_run0_eq

def box30204_4_gram5 : Tree 12 := .close 28 0x3241432121303120321021bab2a84286a1b431b4ba94a164823082bab4a8b3a8ba98b49832a7b3846184a8649864a3648643804340724230
private theorem box30204_4_gram5_checked : box30204_4_gram5.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box30204_4_gram5_run (by decide +kernel)

def box30204_4_gram3 : Tree 12 := .split 12 0x31202197618474937193312081b932a793a69864a3648643 3 4 (65955690747601) box30204_4_gram4 box30204_4_gram5
private theorem box30204_4_gram3_checked : box30204_4_gram3.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30204_4_gram3_run box30204_4_gram3_left_eq box30204_4_gram3_right_eq box30204_4_gram4_checked box30204_4_gram5_checked

def box30204_4_gram1 : Tree 12 := .split 5 0x6072769393a6a364a394 3 4 (50298311910963) box30204_4_gram2 box30204_4_gram3
private theorem box30204_4_gram1_checked : box30204_4_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_4_gram1_run box30204_4_gram1_left_eq box30204_4_gram1_right_eq box30204_4_gram2_checked box30204_4_gram3_checked

private def box30204_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram0_right.bind (run row30204Orientation.signs 3 0xb38431845364))).map Grid.toRows)
private def box30204_4_gram6_run0 : Option (Grid 12) := box30204_4_gram6_run0Rows.map Grid.ofRows
private theorem box30204_4_gram6_run0_eq : (box30204_4_gram0_right.bind (run row30204Orientation.signs 3 0xb38431845364)) = box30204_4_gram6_run0 := by decide +kernel

private theorem box30204_4_gram6_run : box30204_4_gram0_right.bind (run row30204Orientation.signs 3 0xb38431845364) = box30204_4_gram6_run0 :=
  box30204_4_gram6_run0_eq

private def box30204_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_4_gram6_run0 0 0 3 4 (112927827257517) false).map Grid.toRows)
private def box30204_4_gram6_left : Option (Grid 12) := box30204_4_gram6_leftRows.map Grid.ofRows
private theorem box30204_4_gram6_left_eq : splitChild? row30204Orientation.signs box30204_4_gram6_run0 0 0 3 4 (112927827257517) false = box30204_4_gram6_left := by decide +kernel

private def box30204_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_4_gram6_run0 0 0 3 4 (112927827257517) true).map Grid.toRows)
private def box30204_4_gram6_right : Option (Grid 12) := box30204_4_gram6_rightRows.map Grid.ofRows
private theorem box30204_4_gram6_right_eq : splitChild? row30204Orientation.signs box30204_4_gram6_run0 0 0 3 4 (112927827257517) true = box30204_4_gram6_right := by decide +kernel

private def box30204_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram6_left.bind (run row30204Orientation.signs 32 0x8163864381434382615286426542314254618261426182314231823061302130312032102197719591846184318495b37193814380436072b391312082ba81b95397219771959184816495b376a3b2a3549371938143615242302130312081b9b3a832a793a6a8949864a3643264864395436543))).map Grid.toRows)
private def box30204_4_gram7_run0 : Option (Grid 12) := box30204_4_gram7_run0Rows.map Grid.ofRows
private theorem box30204_4_gram7_run0_eq : (box30204_4_gram6_left.bind (run row30204Orientation.signs 32 0x8163864381434382615286426542314254618261426182314231823061302130312032102197719591846184318495b37193814380436072b391312082ba81b95397219771959184816495b376a3b2a3549371938143615242302130312081b9b3a832a793a6a8949864a3643264864395436543)) = box30204_4_gram7_run0 := by decide +kernel

private def box30204_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram7_run0.bind (run row30204Orientation.signs 26 0x8163864381434382615286426542314254618261426182314231823061302130312032102197719591846184318495b371938143))).map Grid.toRows)
private def box30204_4_gram7_run32 : Option (Grid 12) := box30204_4_gram7_run32Rows.map Grid.ofRows
private theorem box30204_4_gram7_run32_eq : (box30204_4_gram7_run0.bind (run row30204Orientation.signs 26 0x8163864381434382615286426542314254618261426182314231823061302130312032102197719591846184318495b371938143)) = box30204_4_gram7_run32 := by decide +kernel

private theorem box30204_4_gram7_run : box30204_4_gram6_left.bind (run row30204Orientation.signs 58 0x8163864381434382615286426542314254618261426182314231823061302130312032102197719591846184318495b37193814380436072b391312082ba81b95397219771959184816495b376a3b2a3549371938143615242302130312081b9b3a832a793a6a8949864a3643264864395436543) = box30204_4_gram7_run32 :=
  run_from_eq row30204Orientation.signs 32 26 0x8163864381434382615286426542314254618261426182314231823061302130312032102197719591846184318495b37193814380436072b391312082ba81b95397219771959184816495b376a3b2a3549371938143615242302130312081b9b3a832a793a6a8949864a3643264864395436543 box30204_4_gram7_run0_eq (box30204_4_gram7_run32_eq)

def box30204_4_gram7 : Tree 12 := .close 58 0x8163864381434382615286426542314254618261426182314231823061302130312032102197719591846184318495b37193814380436072b391312082ba81b95397219771959184816495b376a3b2a3549371938143615242302130312081b9b3a832a793a6a8949864a3643264864395436543
private theorem box30204_4_gram7_checked : box30204_4_gram7.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box30204_4_gram7_run (by decide +kernel)

private def box30204_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_4_gram6_right.bind (run row30204Orientation.signs 14 0x4321423021303120321021ba4365b265318465743264749354637643))).map Grid.toRows)
private def box30204_4_gram8_run0 : Option (Grid 12) := box30204_4_gram8_run0Rows.map Grid.ofRows
private theorem box30204_4_gram8_run0_eq : (box30204_4_gram6_right.bind (run row30204Orientation.signs 14 0x4321423021303120321021ba4365b265318465743264749354637643)) = box30204_4_gram8_run0 := by decide +kernel

private theorem box30204_4_gram8_run : box30204_4_gram6_right.bind (run row30204Orientation.signs 14 0x4321423021303120321021ba4365b265318465743264749354637643) = box30204_4_gram8_run0 :=
  box30204_4_gram8_run0_eq

def box30204_4_gram8 : Tree 12 := .close 14 0x4321423021303120321021ba4365b265318465743264749354637643
private theorem box30204_4_gram8_checked : box30204_4_gram8.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box30204_4_gram8_run (by decide +kernel)

def box30204_4_gram6 : Tree 12 := .split 3 0xb38431845364 3 4 (112927827257517) box30204_4_gram7 box30204_4_gram8
private theorem box30204_4_gram6_checked : box30204_4_gram6.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_4_gram6_run box30204_4_gram6_left_eq box30204_4_gram6_right_eq box30204_4_gram7_checked box30204_4_gram8_checked

def box30204_4_gram0 : Tree 12 := .split 13 0xb69481b9b4a8b498a8949864a3974397219798a682a642a66194 3 4 (81613069584240) box30204_4_gram1 box30204_4_gram6
private theorem box30204_4_gram0_checked : box30204_4_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_4_start = true :=
  Tree.checkToFrom_split_eq box30204_4_gram0_run box30204_4_gram0_left_eq box30204_4_gram0_right_eq box30204_4_gram1_checked box30204_4_gram6_checked

def box30204_4 : CoherenceTree 12 := .box box30204_4_gram0

theorem box30204_4_checked : box30204_4.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30204_4_gram0)
    box30204_4_start_eq box30204_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
