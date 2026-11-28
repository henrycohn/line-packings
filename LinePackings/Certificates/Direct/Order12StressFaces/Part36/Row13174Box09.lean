module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13174_9_start : Option (Grid 12) := box13174_9_startRows.map Grid.ofRows
private theorem box13174_9_start_eq : (some (angleStart row13174Pattern row13174Cuts (208959985835573, 209329421742506))) = box13174_9_start := by decide +kernel

private def box13174_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_start.bind (run row13174Orientation.signs 3 0xb385b085a072))).map Grid.toRows)
private def box13174_9_gram0_run0 : Option (Grid 12) := box13174_9_gram0_run0Rows.map Grid.ofRows
private theorem box13174_9_gram0_run0_eq : (box13174_9_start.bind (run row13174Orientation.signs 3 0xb385b085a072)) = box13174_9_gram0_run0 := by decide +kernel

private theorem box13174_9_gram0_run : box13174_9_start.bind (run row13174Orientation.signs 3 0xb385b085a072) = box13174_9_gram0_run0 :=
  box13174_9_gram0_run0_eq

private def box13174_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_9_gram0_run0 0 0 5 10 (124844819611439) false).map Grid.toRows)
private def box13174_9_gram0_left : Option (Grid 12) := box13174_9_gram0_leftRows.map Grid.ofRows
private theorem box13174_9_gram0_left_eq : splitChild? row13174Orientation.signs box13174_9_gram0_run0 0 0 5 10 (124844819611439) false = box13174_9_gram0_left := by decide +kernel

private def box13174_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_9_gram0_run0 0 0 5 10 (124844819611439) true).map Grid.toRows)
private def box13174_9_gram0_right : Option (Grid 12) := box13174_9_gram0_rightRows.map Grid.ofRows
private theorem box13174_9_gram0_right_eq : splitChild? row13174Orientation.signs box13174_9_gram0_run0 0 0 5 10 (124844819611439) true = box13174_9_gram0_right := by decide +kernel

private theorem box13174_9_gram1_run : box13174_9_gram0_left.bind (run row13174Orientation.signs 0 0x0) = box13174_9_gram0_left :=
  run_from_zero row13174Orientation.signs 0 box13174_9_gram0_left

private def box13174_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_9_gram0_left 0 0 5 10 (88118423806010) false).map Grid.toRows)
private def box13174_9_gram1_left : Option (Grid 12) := box13174_9_gram1_leftRows.map Grid.ofRows
private theorem box13174_9_gram1_left_eq : splitChild? row13174Orientation.signs box13174_9_gram0_left 0 0 5 10 (88118423806010) false = box13174_9_gram1_left := by decide +kernel

private def box13174_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_9_gram0_left 0 0 5 10 (88118423806010) true).map Grid.toRows)
private def box13174_9_gram1_right : Option (Grid 12) := box13174_9_gram1_rightRows.map Grid.ofRows
private theorem box13174_9_gram1_right_eq : splitChild? row13174Orientation.signs box13174_9_gram0_left 0 0 5 10 (88118423806010) true = box13174_9_gram1_right := by decide +kernel

private def box13174_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_gram1_left.bind (run row13174Orientation.signs 32 0x4310409890a6a0538053506260a8a086a0b4a054506260a8b086a0545062605265a860a886b9b9a4a974a0545043403174baa9b8b7a543a5b875a375b9a4a974a57474baa9b8b7a5b87584754375a57474ba54a7a8b5a3b5b7a5))).map Grid.toRows)
private def box13174_9_gram2_run0 : Option (Grid 12) := box13174_9_gram2_run0Rows.map Grid.ofRows
private theorem box13174_9_gram2_run0_eq : (box13174_9_gram1_left.bind (run row13174Orientation.signs 32 0x4310409890a6a0538053506260a8a086a0b4a054506260a8b086a0545062605265a860a886b9b9a4a974a0545043403174baa9b8b7a543a5b875a375b9a4a974a57474baa9b8b7a5b87584754375a57474ba54a7a8b5a3b5b7a5)) = box13174_9_gram2_run0 := by decide +kernel

private def box13174_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_gram2_run0.bind (run row13174Orientation.signs 13 0x4310409890a6a0538053506260a8a086a0b4a054506260a8b086))).map Grid.toRows)
private def box13174_9_gram2_run32 : Option (Grid 12) := box13174_9_gram2_run32Rows.map Grid.ofRows
private theorem box13174_9_gram2_run32_eq : (box13174_9_gram2_run0.bind (run row13174Orientation.signs 13 0x4310409890a6a0538053506260a8a086a0b4a054506260a8b086)) = box13174_9_gram2_run32 := by decide +kernel

private theorem box13174_9_gram2_run : box13174_9_gram1_left.bind (run row13174Orientation.signs 45 0x4310409890a6a0538053506260a8a086a0b4a054506260a8b086a0545062605265a860a886b9b9a4a974a0545043403174baa9b8b7a543a5b875a375b9a4a974a57474baa9b8b7a5b87584754375a57474ba54a7a8b5a3b5b7a5) = box13174_9_gram2_run32 :=
  run_from_eq row13174Orientation.signs 32 13 0x4310409890a6a0538053506260a8a086a0b4a054506260a8b086a0545062605265a860a886b9b9a4a974a0545043403174baa9b8b7a543a5b875a375b9a4a974a57474baa9b8b7a5b87584754375a57474ba54a7a8b5a3b5b7a5 box13174_9_gram2_run0_eq (box13174_9_gram2_run32_eq)

def box13174_9_gram2 : Tree 12 := .close 45 0x4310409890a6a0538053506260a8a086a0b4a054506260a8b086a0545062605265a860a886b9b9a4a974a0545043403174baa9b8b7a543a5b875a375b9a4a974a57474baa9b8b7a5b87584754375a57474ba54a7a8b5a3b5b7a5
private theorem box13174_9_gram2_checked : box13174_9_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box13174_9_gram2_run (by decide +kernel)

private theorem box13174_9_gram3_run : box13174_9_gram1_right.bind (run row13174Orientation.signs 0 0x0) = box13174_9_gram1_right :=
  run_from_zero row13174Orientation.signs 0 box13174_9_gram1_right

private def box13174_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_9_gram1_right 0 0 5 10 (106481621708724) false).map Grid.toRows)
private def box13174_9_gram3_left : Option (Grid 12) := box13174_9_gram3_leftRows.map Grid.ofRows
private theorem box13174_9_gram3_left_eq : splitChild? row13174Orientation.signs box13174_9_gram1_right 0 0 5 10 (106481621708724) false = box13174_9_gram3_left := by decide +kernel

private def box13174_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_9_gram1_right 0 0 5 10 (106481621708724) true).map Grid.toRows)
private def box13174_9_gram3_right : Option (Grid 12) := box13174_9_gram3_rightRows.map Grid.ofRows
private theorem box13174_9_gram3_right_eq : splitChild? row13174Orientation.signs box13174_9_gram1_right 0 0 5 10 (106481621708724) true = box13174_9_gram3_right := by decide +kernel

private def box13174_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_gram3_left.bind (run row13174Orientation.signs 32 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a350629271213086b965a860a8a086b9a4a05480a3506232a086b9a9b893b8b6a865a860a8a296a086b9a4a05480a350629271213086b9a9b8b6a865a860a8a086b9a4a054506286b9a9b8b6a865a860a8b9a4a054327086b9a9b8b6a850a8b9a4a05470535043403186b9a9b8b875b3754375a974917474ba54bab7a5a875a375))).map Grid.toRows)
private def box13174_9_gram4_run0 : Option (Grid 12) := box13174_9_gram4_run0Rows.map Grid.ofRows
private theorem box13174_9_gram4_run0_eq : (box13174_9_gram3_left.bind (run row13174Orientation.signs 32 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a350629271213086b965a860a8a086b9a4a05480a3506232a086b9a9b893b8b6a865a860a8a296a086b9a4a05480a350629271213086b9a9b8b6a865a860a8a086b9a4a054506286b9a9b8b6a865a860a8b9a4a054327086b9a9b8b6a850a8b9a4a05470535043403186b9a9b8b875b3754375a974917474ba54bab7a5a875a375)) = box13174_9_gram4_run0 := by decide +kernel

private def box13174_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_gram4_run0.bind (run row13174Orientation.signs 32 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a350629271213086b965a860a8a086b9a4a05480a3506232a086b9a9b893b8b6a865a860a8a296a086b9a4a05480a350629271213086b9a9b8b6a865a860a8a086))).map Grid.toRows)
private def box13174_9_gram4_run32 : Option (Grid 12) := box13174_9_gram4_run32Rows.map Grid.ofRows
private theorem box13174_9_gram4_run32_eq : (box13174_9_gram4_run0.bind (run row13174Orientation.signs 32 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a350629271213086b965a860a8a086b9a4a05480a3506232a086b9a9b893b8b6a865a860a8a296a086b9a4a05480a350629271213086b9a9b8b6a865a860a8a086)) = box13174_9_gram4_run32 := by decide +kernel

private def box13174_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_gram4_run32.bind (run row13174Orientation.signs 32 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a3))).map Grid.toRows)
private def box13174_9_gram4_run64 : Option (Grid 12) := box13174_9_gram4_run64Rows.map Grid.ofRows
private theorem box13174_9_gram4_run64_eq : (box13174_9_gram4_run32.bind (run row13174Orientation.signs 32 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a3)) = box13174_9_gram4_run64 := by decide +kernel

private def box13174_9_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_gram4_run64.bind (run row13174Orientation.signs 15 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253))).map Grid.toRows)
private def box13174_9_gram4_run96 : Option (Grid 12) := box13174_9_gram4_run96Rows.map Grid.ofRows
private theorem box13174_9_gram4_run96_eq : (box13174_9_gram4_run64.bind (run row13174Orientation.signs 15 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253)) = box13174_9_gram4_run96 := by decide +kernel

private theorem box13174_9_gram4_run : box13174_9_gram3_left.bind (run row13174Orientation.signs 111 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a350629271213086b965a860a8a086b9a4a05480a3506232a086b9a9b893b8b6a865a860a8a296a086b9a4a05480a350629271213086b9a9b8b6a865a860a8a086b9a4a054506286b9a9b8b6a865a860a8b9a4a054327086b9a9b8b6a850a8b9a4a05470535043403186b9a9b8b875b3754375a974917474ba54bab7a5a875a375) = box13174_9_gram4_run96 :=
  run_from_eq row13174Orientation.signs 32 79 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a350629271213086b965a860a8a086b9a4a05480a3506232a086b9a9b893b8b6a865a860a8a296a086b9a4a05480a350629271213086b9a9b8b6a865a860a8a086b9a4a054506286b9a9b8b6a865a860a8b9a4a054327086b9a9b8b6a850a8b9a4a05470535043403186b9a9b8b875b3754375a974917474ba54bab7a5a875a375 box13174_9_gram4_run0_eq (run_from_eq row13174Orientation.signs 32 47 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a350629271213086b965a860a8a086b9a4a05480a3506232a086b9a9b893b8b6a865a860a8a296a086b9a4a05480a350629271213086b9a9b8b6a865a860a8a086 box13174_9_gram4_run32_eq (run_from_eq row13174Orientation.signs 32 15 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a3 box13174_9_gram4_run64_eq (box13174_9_gram4_run96_eq)))

def box13174_9_gram4 : Tree 12 := .close 111 0x82a6a28682a5a285825332403287a29672b542b582a592b382a3b253a253425332a0b296a296a08642b5a05492b380a3b2538253506232a0a9b893b8b6a860a8a296a086a05492b380a350a3b253506232a060a8a296a086a05480a350a350629271213086b965a860a8a086b9a4a05480a3506232a086b9a9b893b8b6a865a860a8a296a086b9a4a05480a350629271213086b9a9b8b6a865a860a8a086b9a4a054506286b9a9b8b6a865a860a8b9a4a054327086b9a9b8b6a850a8b9a4a05470535043403186b9a9b8b875b3754375a974917474ba54bab7a5a875a375
private theorem box13174_9_gram4_checked : box13174_9_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box13174_9_gram4_run (by decide +kernel)

private def box13174_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_gram3_right.bind (run row13174Orientation.signs 5 0xa4b5a5b454baa5b454ba))).map Grid.toRows)
private def box13174_9_gram5_run0 : Option (Grid 12) := box13174_9_gram5_run0Rows.map Grid.ofRows
private theorem box13174_9_gram5_run0_eq : (box13174_9_gram3_right.bind (run row13174Orientation.signs 5 0xa4b5a5b454baa5b454ba)) = box13174_9_gram5_run0 := by decide +kernel

private theorem box13174_9_gram5_run : box13174_9_gram3_right.bind (run row13174Orientation.signs 5 0xa4b5a5b454baa5b454ba) = box13174_9_gram5_run0 :=
  box13174_9_gram5_run0_eq

def box13174_9_gram5 : Tree 12 := .close 5 0xa4b5a5b454baa5b454ba
private theorem box13174_9_gram5_checked : box13174_9_gram5.checkToFrom row13174Orientation.signs (fun _ => false) box13174_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box13174_9_gram5_run (by decide +kernel)

def box13174_9_gram3 : Tree 12 := .split 0 0x0 5 10 (106481621708724) box13174_9_gram4 box13174_9_gram5
private theorem box13174_9_gram3_checked : box13174_9_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box13174_9_gram3_run box13174_9_gram3_left_eq box13174_9_gram3_right_eq box13174_9_gram4_checked box13174_9_gram5_checked

def box13174_9_gram1 : Tree 12 := .split 0 0x0 5 10 (88118423806010) box13174_9_gram2 box13174_9_gram3
private theorem box13174_9_gram1_checked : box13174_9_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_9_gram1_run box13174_9_gram1_left_eq box13174_9_gram1_right_eq box13174_9_gram2_checked box13174_9_gram3_checked

private def box13174_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_9_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba))).map Grid.toRows)
private def box13174_9_gram6_run0 : Option (Grid 12) := box13174_9_gram6_run0Rows.map Grid.ofRows
private theorem box13174_9_gram6_run0_eq : (box13174_9_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba)) = box13174_9_gram6_run0 := by decide +kernel

private theorem box13174_9_gram6_run : box13174_9_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba) = box13174_9_gram6_run0 :=
  box13174_9_gram6_run0_eq

def box13174_9_gram6 : Tree 12 := .close 4 0xa5b454baa5b454ba
private theorem box13174_9_gram6_checked : box13174_9_gram6.checkToFrom row13174Orientation.signs (fun _ => false) box13174_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_9_gram6_run (by decide +kernel)

def box13174_9_gram0 : Tree 12 := .split 3 0xb385b085a072 5 10 (124844819611439) box13174_9_gram1 box13174_9_gram6
private theorem box13174_9_gram0_checked : box13174_9_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_9_start = true :=
  Tree.checkToFrom_split_eq box13174_9_gram0_run box13174_9_gram0_left_eq box13174_9_gram0_right_eq box13174_9_gram1_checked box13174_9_gram6_checked

def box13174_9 : CoherenceTree 12 := .box box13174_9_gram0

theorem box13174_9_checked : box13174_9.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13174_9_gram0)
    box13174_9_start_eq box13174_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
