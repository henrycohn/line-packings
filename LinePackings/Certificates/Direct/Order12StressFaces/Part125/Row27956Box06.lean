module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27956_6_start : Option (Grid 12) := box27956_6_startRows.map Grid.ofRows
private theorem box27956_6_start_eq : (some (angleStart row27956Pattern row27956Cuts (207851678114774, 208221114021707))) = box27956_6_start := by decide +kernel

private def box27956_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_start.bind (run row27956Orientation.signs 9 0x32105021215098b173818571437185415021))).map Grid.toRows)
private def box27956_6_gram0_run0 : Option (Grid 12) := box27956_6_gram0_run0Rows.map Grid.ofRows
private theorem box27956_6_gram0_run0_eq : (box27956_6_start.bind (run row27956Orientation.signs 9 0x32105021215098b173818571437185415021)) = box27956_6_gram0_run0 := by decide +kernel

private theorem box27956_6_gram0_run : box27956_6_start.bind (run row27956Orientation.signs 9 0x32105021215098b173818571437185415021) = box27956_6_gram0_run0 :=
  box27956_6_gram0_run0_eq

private def box27956_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_6_gram0_run0 0 0 3 7 (102676686266860) false).map Grid.toRows)
private def box27956_6_gram0_left : Option (Grid 12) := box27956_6_gram0_leftRows.map Grid.ofRows
private theorem box27956_6_gram0_left_eq : splitChild? row27956Orientation.signs box27956_6_gram0_run0 0 0 3 7 (102676686266860) false = box27956_6_gram0_left := by decide +kernel

private def box27956_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_6_gram0_run0 0 0 3 7 (102676686266860) true).map Grid.toRows)
private def box27956_6_gram0_right : Option (Grid 12) := box27956_6_gram0_rightRows.map Grid.ofRows
private theorem box27956_6_gram0_right_eq : splitChild? row27956Orientation.signs box27956_6_gram0_run0 0 0 3 7 (102676686266860) true = box27956_6_gram0_right := by decide +kernel

private theorem box27956_6_gram1_run : box27956_6_gram0_left.bind (run row27956Orientation.signs 0 0x0) = box27956_6_gram0_left :=
  run_from_zero row27956Orientation.signs 0 box27956_6_gram0_left

private def box27956_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_6_gram0_left 0 0 3 7 (64086328335979) false).map Grid.toRows)
private def box27956_6_gram1_left : Option (Grid 12) := box27956_6_gram1_leftRows.map Grid.ofRows
private theorem box27956_6_gram1_left_eq : splitChild? row27956Orientation.signs box27956_6_gram0_left 0 0 3 7 (64086328335979) false = box27956_6_gram1_left := by decide +kernel

private def box27956_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_6_gram0_left 0 0 3 7 (64086328335979) true).map Grid.toRows)
private def box27956_6_gram1_right : Option (Grid 12) := box27956_6_gram1_rightRows.map Grid.ofRows
private theorem box27956_6_gram1_right_eq : splitChild? row27956Orientation.signs box27956_6_gram0_left 0 0 3 7 (64086328335979) true = box27956_6_gram1_right := by decide +kernel

private def box27956_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram1_left.bind (run row27956Orientation.signs 32 0x321032a521a5a395a574a274a174a754a5935273a753a352a74252714271327142312130732032a5a3955273a253a352534132a5a3955273a253437153413270a395437553717031))).map Grid.toRows)
private def box27956_6_gram2_run0 : Option (Grid 12) := box27956_6_gram2_run0Rows.map Grid.ofRows
private theorem box27956_6_gram2_run0_eq : (box27956_6_gram1_left.bind (run row27956Orientation.signs 32 0x321032a521a5a395a574a274a174a754a5935273a753a352a74252714271327142312130732032a5a3955273a253a352534132a5a3955273a253437153413270a395437553717031)) = box27956_6_gram2_run0 := by decide +kernel

private def box27956_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram2_run0.bind (run row27956Orientation.signs 4 0x321032a521a5a395))).map Grid.toRows)
private def box27956_6_gram2_run32 : Option (Grid 12) := box27956_6_gram2_run32Rows.map Grid.ofRows
private theorem box27956_6_gram2_run32_eq : (box27956_6_gram2_run0.bind (run row27956Orientation.signs 4 0x321032a521a5a395)) = box27956_6_gram2_run32 := by decide +kernel

private theorem box27956_6_gram2_run : box27956_6_gram1_left.bind (run row27956Orientation.signs 36 0x321032a521a5a395a574a274a174a754a5935273a753a352a74252714271327142312130732032a5a3955273a253a352534132a5a3955273a253437153413270a395437553717031) = box27956_6_gram2_run32 :=
  run_from_eq row27956Orientation.signs 32 4 0x321032a521a5a395a574a274a174a754a5935273a753a352a74252714271327142312130732032a5a3955273a253a352534132a5a3955273a253437153413270a395437553717031 box27956_6_gram2_run0_eq (box27956_6_gram2_run32_eq)

def box27956_6_gram2 : Tree 12 := .close 36 0x321032a521a5a395a574a274a174a754a5935273a753a352a74252714271327142312130732032a5a3955273a253a352534132a5a3955273a253437153413270a395437553717031
private theorem box27956_6_gram2_checked : box27956_6_gram2.checkToFrom row27956Orientation.signs (fun _ => false) box27956_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27956_6_gram2_run (by decide +kernel)

private def box27956_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram1_right.bind (run row27956Orientation.signs 32 0x32a5a253a35252712130321092a532a5a253a35252712130321032a5a253925352712130321032a5a39553412130321032a5a25343713270213032a5a395437553717031))).map Grid.toRows)
private def box27956_6_gram3_run0 : Option (Grid 12) := box27956_6_gram3_run0Rows.map Grid.ofRows
private theorem box27956_6_gram3_run0_eq : (box27956_6_gram1_right.bind (run row27956Orientation.signs 32 0x32a5a253a35252712130321092a532a5a253a35252712130321032a5a253925352712130321032a5a39553412130321032a5a25343713270213032a5a395437553717031)) = box27956_6_gram3_run0 := by decide +kernel

private def box27956_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram3_run0.bind (run row27956Orientation.signs 2 0x32a5a253))).map Grid.toRows)
private def box27956_6_gram3_run32 : Option (Grid 12) := box27956_6_gram3_run32Rows.map Grid.ofRows
private theorem box27956_6_gram3_run32_eq : (box27956_6_gram3_run0.bind (run row27956Orientation.signs 2 0x32a5a253)) = box27956_6_gram3_run32 := by decide +kernel

private theorem box27956_6_gram3_run : box27956_6_gram1_right.bind (run row27956Orientation.signs 34 0x32a5a253a35252712130321092a532a5a253a35252712130321032a5a253925352712130321032a5a39553412130321032a5a25343713270213032a5a395437553717031) = box27956_6_gram3_run32 :=
  run_from_eq row27956Orientation.signs 32 2 0x32a5a253a35252712130321092a532a5a253a35252712130321032a5a253925352712130321032a5a39553412130321032a5a25343713270213032a5a395437553717031 box27956_6_gram3_run0_eq (box27956_6_gram3_run32_eq)

private def box27956_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_6_gram3_run32 0 0 3 7 (83381507301419) false).map Grid.toRows)
private def box27956_6_gram3_left : Option (Grid 12) := box27956_6_gram3_leftRows.map Grid.ofRows
private theorem box27956_6_gram3_left_eq : splitChild? row27956Orientation.signs box27956_6_gram3_run32 0 0 3 7 (83381507301419) false = box27956_6_gram3_left := by decide +kernel

private def box27956_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_6_gram3_run32 0 0 3 7 (83381507301419) true).map Grid.toRows)
private def box27956_6_gram3_right : Option (Grid 12) := box27956_6_gram3_rightRows.map Grid.ofRows
private theorem box27956_6_gram3_right_eq : splitChild? row27956Orientation.signs box27956_6_gram3_run32 0 0 3 7 (83381507301419) true = box27956_6_gram3_right := by decide +kernel

private def box27956_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram3_left.bind (run row27956Orientation.signs 30 0x312032a521a5a395a574a274a174a754a5935273a753a543a35252714271534142313270213032a5a3955273a253a352537143713271703121303210))).map Grid.toRows)
private def box27956_6_gram4_run0 : Option (Grid 12) := box27956_6_gram4_run0Rows.map Grid.ofRows
private theorem box27956_6_gram4_run0_eq : (box27956_6_gram3_left.bind (run row27956Orientation.signs 30 0x312032a521a5a395a574a274a174a754a5935273a753a543a35252714271534142313270213032a5a3955273a253a352537143713271703121303210)) = box27956_6_gram4_run0 := by decide +kernel

private theorem box27956_6_gram4_run : box27956_6_gram3_left.bind (run row27956Orientation.signs 30 0x312032a521a5a395a574a274a174a754a5935273a753a543a35252714271534142313270213032a5a3955273a253a352537143713271703121303210) = box27956_6_gram4_run0 :=
  box27956_6_gram4_run0_eq

def box27956_6_gram4 : Tree 12 := .close 30 0x312032a521a5a395a574a274a174a754a5935273a753a543a35252714271534142313270213032a5a3955273a253a352537143713271703121303210
private theorem box27956_6_gram4_checked : box27956_6_gram4.checkToFrom row27956Orientation.signs (fun _ => false) box27956_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27956_6_gram4_run (by decide +kernel)

private def box27956_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram3_right.bind (run row27956Orientation.signs 32 0xa682a862a28182712130321082a632a5a395a184a574a174a893a793a862a352a28182715271a821a7212130972092a532a5a395a184a89398739073a7539753a253a543a35284718271527153413270213032a5a3959783817398525371437182715271703121303210))).map Grid.toRows)
private def box27956_6_gram5_run0 : Option (Grid 12) := box27956_6_gram5_run0Rows.map Grid.ofRows
private theorem box27956_6_gram5_run0_eq : (box27956_6_gram3_right.bind (run row27956Orientation.signs 32 0xa682a862a28182712130321082a632a5a395a184a574a174a893a793a862a352a28182715271a821a7212130972092a532a5a395a184a89398739073a7539753a253a543a35284718271527153413270213032a5a3959783817398525371437182715271703121303210)) = box27956_6_gram5_run0 := by decide +kernel

private def box27956_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram5_run0.bind (run row27956Orientation.signs 21 0xa682a862a28182712130321082a632a5a395a184a574a174a893a793a862a352a28182715271a821a721))).map Grid.toRows)
private def box27956_6_gram5_run32 : Option (Grid 12) := box27956_6_gram5_run32Rows.map Grid.ofRows
private theorem box27956_6_gram5_run32_eq : (box27956_6_gram5_run0.bind (run row27956Orientation.signs 21 0xa682a862a28182712130321082a632a5a395a184a574a174a893a793a862a352a28182715271a821a721)) = box27956_6_gram5_run32 := by decide +kernel

private theorem box27956_6_gram5_run : box27956_6_gram3_right.bind (run row27956Orientation.signs 53 0xa682a862a28182712130321082a632a5a395a184a574a174a893a793a862a352a28182715271a821a7212130972092a532a5a395a184a89398739073a7539753a253a543a35284718271527153413270213032a5a3959783817398525371437182715271703121303210) = box27956_6_gram5_run32 :=
  run_from_eq row27956Orientation.signs 32 21 0xa682a862a28182712130321082a632a5a395a184a574a174a893a793a862a352a28182715271a821a7212130972092a532a5a395a184a89398739073a7539753a253a543a35284718271527153413270213032a5a3959783817398525371437182715271703121303210 box27956_6_gram5_run0_eq (box27956_6_gram5_run32_eq)

def box27956_6_gram5 : Tree 12 := .close 53 0xa682a862a28182712130321082a632a5a395a184a574a174a893a793a862a352a28182715271a821a7212130972092a532a5a395a184a89398739073a7539753a253a543a35284718271527153413270213032a5a3959783817398525371437182715271703121303210
private theorem box27956_6_gram5_checked : box27956_6_gram5.checkToFrom row27956Orientation.signs (fun _ => false) box27956_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27956_6_gram5_run (by decide +kernel)

def box27956_6_gram3 : Tree 12 := .split 34 0x32a5a253a35252712130321092a532a5a253a35252712130321032a5a253925352712130321032a5a39553412130321032a5a25343713270213032a5a395437553717031 3 7 (83381507301419) box27956_6_gram4 box27956_6_gram5
private theorem box27956_6_gram3_checked : box27956_6_gram3.checkToFrom row27956Orientation.signs (fun _ => false) box27956_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27956_6_gram3_run box27956_6_gram3_left_eq box27956_6_gram3_right_eq box27956_6_gram4_checked box27956_6_gram5_checked

def box27956_6_gram1 : Tree 12 := .split 0 0x0 3 7 (64086328335979) box27956_6_gram2 box27956_6_gram3
private theorem box27956_6_gram1_checked : box27956_6_gram1.checkToFrom row27956Orientation.signs (fun _ => false) box27956_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27956_6_gram1_run box27956_6_gram1_left_eq box27956_6_gram1_right_eq box27956_6_gram2_checked box27956_6_gram3_checked

private def box27956_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram0_right.bind (run row27956Orientation.signs 32 0x92a5a574a274a7939783928395738273a352a742527142717321532121303210a395a295a574a7939783928382739753a352a74252714271732153212130321092a5a395a295928382715271213053103210987597832173975392534253504343713271))).map Grid.toRows)
private def box27956_6_gram6_run0 : Option (Grid 12) := box27956_6_gram6_run0Rows.map Grid.ofRows
private theorem box27956_6_gram6_run0_eq : (box27956_6_gram0_right.bind (run row27956Orientation.signs 32 0x92a5a574a274a7939783928395738273a352a742527142717321532121303210a395a295a574a7939783928382739753a352a74252714271732153212130321092a5a395a295928382715271213053103210987597832173975392534253504343713271)) = box27956_6_gram6_run0 := by decide +kernel

private def box27956_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_6_gram6_run0.bind (run row27956Orientation.signs 18 0x92a5a574a274a7939783928395738273a352a742527142717321532121303210a395a295))).map Grid.toRows)
private def box27956_6_gram6_run32 : Option (Grid 12) := box27956_6_gram6_run32Rows.map Grid.ofRows
private theorem box27956_6_gram6_run32_eq : (box27956_6_gram6_run0.bind (run row27956Orientation.signs 18 0x92a5a574a274a7939783928395738273a352a742527142717321532121303210a395a295)) = box27956_6_gram6_run32 := by decide +kernel

private theorem box27956_6_gram6_run : box27956_6_gram0_right.bind (run row27956Orientation.signs 50 0x92a5a574a274a7939783928395738273a352a742527142717321532121303210a395a295a574a7939783928382739753a352a74252714271732153212130321092a5a395a295928382715271213053103210987597832173975392534253504343713271) = box27956_6_gram6_run32 :=
  run_from_eq row27956Orientation.signs 32 18 0x92a5a574a274a7939783928395738273a352a742527142717321532121303210a395a295a574a7939783928382739753a352a74252714271732153212130321092a5a395a295928382715271213053103210987597832173975392534253504343713271 box27956_6_gram6_run0_eq (box27956_6_gram6_run32_eq)

def box27956_6_gram6 : Tree 12 := .close 50 0x92a5a574a274a7939783928395738273a352a742527142717321532121303210a395a295a574a7939783928382739753a352a74252714271732153212130321092a5a395a295928382715271213053103210987597832173975392534253504343713271
private theorem box27956_6_gram6_checked : box27956_6_gram6.checkToFrom row27956Orientation.signs (fun _ => false) box27956_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box27956_6_gram6_run (by decide +kernel)

def box27956_6_gram0 : Tree 12 := .split 9 0x32105021215098b173818571437185415021 3 7 (102676686266860) box27956_6_gram1 box27956_6_gram6
private theorem box27956_6_gram0_checked : box27956_6_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_6_start = true :=
  Tree.checkToFrom_split_eq box27956_6_gram0_run box27956_6_gram0_left_eq box27956_6_gram0_right_eq box27956_6_gram1_checked box27956_6_gram6_checked

def box27956_6 : CoherenceTree 12 := .box box27956_6_gram0

theorem box27956_6_checked : box27956_6.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27956_6_gram0)
    box27956_6_start_eq box27956_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
