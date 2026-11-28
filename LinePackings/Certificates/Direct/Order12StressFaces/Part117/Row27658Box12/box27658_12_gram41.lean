module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram40_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270))).map Grid.toRows)
private def box27658_12_gram41_run0 : Option (Grid 12) := box27658_12_gram41_run0Rows.map Grid.ofRows
private theorem box27658_12_gram41_run0_eq : (box27658_12_gram40_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270)) = box27658_12_gram41_run0 := by decide +kernel

private theorem box27658_12_gram41_run : box27658_12_gram40_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270) = box27658_12_gram41_run0 :=
  box27658_12_gram41_run0_eq

private def box27658_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram41_run0 0 0 1 7 (-92997719735622) false).map Grid.toRows)
private def box27658_12_gram41_left : Option (Grid 12) := box27658_12_gram41_leftRows.map Grid.ofRows
private theorem box27658_12_gram41_left_eq : splitChild? row27658Orientation.signs box27658_12_gram41_run0 0 0 1 7 (-92997719735622) false = box27658_12_gram41_left := by decide +kernel

private def box27658_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram41_run0 0 0 1 7 (-92997719735622) true).map Grid.toRows)
private def box27658_12_gram41_right : Option (Grid 12) := box27658_12_gram41_rightRows.map Grid.ofRows
private theorem box27658_12_gram41_right_eq : splitChild? row27658Orientation.signs box27658_12_gram41_run0 0 0 1 7 (-92997719735622) true = box27658_12_gram41_right := by decide +kernel

private theorem box27658_12_gram42_run : box27658_12_gram41_left.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram41_left :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram41_left

private def box27658_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram41_left 0 0 0 7 (48370867256456) false).map Grid.toRows)
private def box27658_12_gram42_left : Option (Grid 12) := box27658_12_gram42_leftRows.map Grid.ofRows
private theorem box27658_12_gram42_left_eq : splitChild? row27658Orientation.signs box27658_12_gram41_left 0 0 0 7 (48370867256456) false = box27658_12_gram42_left := by decide +kernel

private def box27658_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram41_left 0 0 0 7 (48370867256456) true).map Grid.toRows)
private def box27658_12_gram42_right : Option (Grid 12) := box27658_12_gram42_rightRows.map Grid.ofRows
private theorem box27658_12_gram42_right_eq : splitChild? row27658Orientation.signs box27658_12_gram41_left 0 0 0 7 (48370867256456) true = box27658_12_gram42_right := by decide +kernel

private def box27658_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram42_left.bind (run row27658Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27658_12_gram43_run0 : Option (Grid 12) := box27658_12_gram43_run0Rows.map Grid.ofRows
private theorem box27658_12_gram43_run0_eq : (box27658_12_gram42_left.bind (run row27658Orientation.signs 2 0x73207310)) = box27658_12_gram43_run0 := by decide +kernel

private theorem box27658_12_gram43_run : box27658_12_gram42_left.bind (run row27658Orientation.signs 2 0x73207310) = box27658_12_gram43_run0 :=
  box27658_12_gram43_run0_eq

def box27658_12_gram43 : Tree 12 := .close 2 0x73207310
private theorem box27658_12_gram43_checked : box27658_12_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram43_run (by decide +kernel)

private def box27658_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram42_right.bind (run row27658Orientation.signs 10 0x8073507353215021213073203210213032707310))).map Grid.toRows)
private def box27658_12_gram44_run0 : Option (Grid 12) := box27658_12_gram44_run0Rows.map Grid.ofRows
private theorem box27658_12_gram44_run0_eq : (box27658_12_gram42_right.bind (run row27658Orientation.signs 10 0x8073507353215021213073203210213032707310)) = box27658_12_gram44_run0 := by decide +kernel

private theorem box27658_12_gram44_run : box27658_12_gram42_right.bind (run row27658Orientation.signs 10 0x8073507353215021213073203210213032707310) = box27658_12_gram44_run0 :=
  box27658_12_gram44_run0_eq

private def box27658_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram44_run0 0 0 1 7 (-104065979444149) false).map Grid.toRows)
private def box27658_12_gram44_left : Option (Grid 12) := box27658_12_gram44_leftRows.map Grid.ofRows
private theorem box27658_12_gram44_left_eq : splitChild? row27658Orientation.signs box27658_12_gram44_run0 0 0 1 7 (-104065979444149) false = box27658_12_gram44_left := by decide +kernel

private def box27658_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram44_run0 0 0 1 7 (-104065979444149) true).map Grid.toRows)
private def box27658_12_gram44_right : Option (Grid 12) := box27658_12_gram44_rightRows.map Grid.ofRows
private theorem box27658_12_gram44_right_eq : splitChild? row27658Orientation.signs box27658_12_gram44_run0 0 0 1 7 (-104065979444149) true = box27658_12_gram44_right := by decide +kernel

private def box27658_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram44_left.bind (run row27658Orientation.signs 9 0xb0834051b384865350714350507454714071))).map Grid.toRows)
private def box27658_12_gram45_run0 : Option (Grid 12) := box27658_12_gram45_run0Rows.map Grid.ofRows
private theorem box27658_12_gram45_run0_eq : (box27658_12_gram44_left.bind (run row27658Orientation.signs 9 0xb0834051b384865350714350507454714071)) = box27658_12_gram45_run0 := by decide +kernel

private theorem box27658_12_gram45_run : box27658_12_gram44_left.bind (run row27658Orientation.signs 9 0xb0834051b384865350714350507454714071) = box27658_12_gram45_run0 :=
  box27658_12_gram45_run0_eq

private def box27658_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram45_run0 0 0 0 7 (59262220142455) false).map Grid.toRows)
private def box27658_12_gram45_left : Option (Grid 12) := box27658_12_gram45_leftRows.map Grid.ofRows
private theorem box27658_12_gram45_left_eq : splitChild? row27658Orientation.signs box27658_12_gram45_run0 0 0 0 7 (59262220142455) false = box27658_12_gram45_left := by decide +kernel

private def box27658_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram45_run0 0 0 0 7 (59262220142455) true).map Grid.toRows)
private def box27658_12_gram45_right : Option (Grid 12) := box27658_12_gram45_rightRows.map Grid.ofRows
private theorem box27658_12_gram45_right_eq : splitChild? row27658Orientation.signs box27658_12_gram45_run0 0 0 0 7 (59262220142455) true = box27658_12_gram45_right := by decide +kernel

private def box27658_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram45_left.bind (run row27658Orientation.signs 1 0x5170))).map Grid.toRows)
private def box27658_12_gram46_run0 : Option (Grid 12) := box27658_12_gram46_run0Rows.map Grid.ofRows
private theorem box27658_12_gram46_run0_eq : (box27658_12_gram45_left.bind (run row27658Orientation.signs 1 0x5170)) = box27658_12_gram46_run0 := by decide +kernel

private theorem box27658_12_gram46_run : box27658_12_gram45_left.bind (run row27658Orientation.signs 1 0x5170) = box27658_12_gram46_run0 :=
  box27658_12_gram46_run0_eq

def box27658_12_gram46 : Tree 12 := .close 1 0x5170
private theorem box27658_12_gram46_checked : box27658_12_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram46_run (by decide +kernel)

private def box27658_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram45_right.bind (run row27658Orientation.signs 19 0xb2909740954073203210b0848073925390532130732053103210527180713270217095407310))).map Grid.toRows)
private def box27658_12_gram47_run0 : Option (Grid 12) := box27658_12_gram47_run0Rows.map Grid.ofRows
private theorem box27658_12_gram47_run0_eq : (box27658_12_gram45_right.bind (run row27658Orientation.signs 19 0xb2909740954073203210b0848073925390532130732053103210527180713270217095407310)) = box27658_12_gram47_run0 := by decide +kernel

private theorem box27658_12_gram47_run : box27658_12_gram45_right.bind (run row27658Orientation.signs 19 0xb2909740954073203210b0848073925390532130732053103210527180713270217095407310) = box27658_12_gram47_run0 :=
  box27658_12_gram47_run0_eq

private def box27658_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram47_run0 0 0 1 7 (-109600109298413) false).map Grid.toRows)
private def box27658_12_gram47_left : Option (Grid 12) := box27658_12_gram47_leftRows.map Grid.ofRows
private theorem box27658_12_gram47_left_eq : splitChild? row27658Orientation.signs box27658_12_gram47_run0 0 0 1 7 (-109600109298413) false = box27658_12_gram47_left := by decide +kernel

private def box27658_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram47_run0 0 0 1 7 (-109600109298413) true).map Grid.toRows)
private def box27658_12_gram47_right : Option (Grid 12) := box27658_12_gram47_rightRows.map Grid.ofRows
private theorem box27658_12_gram47_right_eq : splitChild? row27658Orientation.signs box27658_12_gram47_run0 0 0 1 7 (-109600109298413) true = box27658_12_gram47_right := by decide +kernel

private def box27658_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram47_left.bind (run row27658Orientation.signs 17 0x90539540905340515341435095403210807354714371827180715071502121707310))).map Grid.toRows)
private def box27658_12_gram48_run0 : Option (Grid 12) := box27658_12_gram48_run0Rows.map Grid.ofRows
private theorem box27658_12_gram48_run0_eq : (box27658_12_gram47_left.bind (run row27658Orientation.signs 17 0x90539540905340515341435095403210807354714371827180715071502121707310)) = box27658_12_gram48_run0 := by decide +kernel

private theorem box27658_12_gram48_run : box27658_12_gram47_left.bind (run row27658Orientation.signs 17 0x90539540905340515341435095403210807354714371827180715071502121707310) = box27658_12_gram48_run0 :=
  box27658_12_gram48_run0_eq

private def box27658_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram48_run0 0 0 0 7 (64707896585455) false).map Grid.toRows)
private def box27658_12_gram48_left : Option (Grid 12) := box27658_12_gram48_leftRows.map Grid.ofRows
private theorem box27658_12_gram48_left_eq : splitChild? row27658Orientation.signs box27658_12_gram48_run0 0 0 0 7 (64707896585455) false = box27658_12_gram48_left := by decide +kernel

private def box27658_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram48_run0 0 0 0 7 (64707896585455) true).map Grid.toRows)
private def box27658_12_gram48_right : Option (Grid 12) := box27658_12_gram48_rightRows.map Grid.ofRows
private theorem box27658_12_gram48_right_eq : splitChild? row27658Orientation.signs box27658_12_gram48_run0 0 0 0 7 (64707896585455) true = box27658_12_gram48_right := by decide +kernel

private def box27658_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram48_left.bind (run row27658Orientation.signs 29 0x9563635265329540321065ba63977632b6814051862121307320531052103210b593b19381939873827361325071987032709170217097407310))).map Grid.toRows)
private def box27658_12_gram49_run0 : Option (Grid 12) := box27658_12_gram49_run0Rows.map Grid.ofRows
private theorem box27658_12_gram49_run0_eq : (box27658_12_gram48_left.bind (run row27658Orientation.signs 29 0x9563635265329540321065ba63977632b6814051862121307320531052103210b593b19381939873827361325071987032709170217097407310)) = box27658_12_gram49_run0 := by decide +kernel

private theorem box27658_12_gram49_run : box27658_12_gram48_left.bind (run row27658Orientation.signs 29 0x9563635265329540321065ba63977632b6814051862121307320531052103210b593b19381939873827361325071987032709170217097407310) = box27658_12_gram49_run0 :=
  box27658_12_gram49_run0_eq

def box27658_12_gram49 : Tree 12 := .close 29 0x9563635265329540321065ba63977632b6814051862121307320531052103210b593b19381939873827361325071987032709170217097407310
private theorem box27658_12_gram49_checked : box27658_12_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram49_run (by decide +kernel)

private def box27658_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram48_right.bind (run row27658Orientation.signs 32 0x956395626352954065ba639590539562b62165bab5939253b681b2818621827095403210b384b184b19381939873907380736132527180715341502198708470437032709170217097407310))).map Grid.toRows)
private def box27658_12_gram50_run0 : Option (Grid 12) := box27658_12_gram50_run0Rows.map Grid.ofRows
private theorem box27658_12_gram50_run0_eq : (box27658_12_gram48_right.bind (run row27658Orientation.signs 32 0x956395626352954065ba639590539562b62165bab5939253b681b2818621827095403210b384b184b19381939873907380736132527180715341502198708470437032709170217097407310)) = box27658_12_gram50_run0 := by decide +kernel

private def box27658_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram50_run0.bind (run row27658Orientation.signs 6 0x956395626352954065ba6395))).map Grid.toRows)
private def box27658_12_gram50_run32 : Option (Grid 12) := box27658_12_gram50_run32Rows.map Grid.ofRows
private theorem box27658_12_gram50_run32_eq : (box27658_12_gram50_run0.bind (run row27658Orientation.signs 6 0x956395626352954065ba6395)) = box27658_12_gram50_run32 := by decide +kernel

private theorem box27658_12_gram50_run : box27658_12_gram48_right.bind (run row27658Orientation.signs 38 0x956395626352954065ba639590539562b62165bab5939253b681b2818621827095403210b384b184b19381939873907380736132527180715341502198708470437032709170217097407310) = box27658_12_gram50_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x956395626352954065ba639590539562b62165bab5939253b681b2818621827095403210b384b184b19381939873907380736132527180715341502198708470437032709170217097407310 box27658_12_gram50_run0_eq (box27658_12_gram50_run32_eq)

def box27658_12_gram50 : Tree 12 := .close 38 0x956395626352954065ba639590539562b62165bab5939253b681b2818621827095403210b384b184b19381939873907380736132527180715341502198708470437032709170217097407310
private theorem box27658_12_gram50_checked : box27658_12_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram50_run (by decide +kernel)

def box27658_12_gram48 : Tree 12 := .split 17 0x90539540905340515341435095403210807354714371827180715071502121707310 0 7 (64707896585455) box27658_12_gram49 box27658_12_gram50
private theorem box27658_12_gram48_checked : box27658_12_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram48_run box27658_12_gram48_left_eq box27658_12_gram48_right_eq box27658_12_gram49_checked box27658_12_gram50_checked

private def box27658_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram47_right.bind (run row27658Orientation.signs 32 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152b621502184709170a4509740b54095402130732053103210b296a0b4b284b184b08481939873827380739253905391526132b681b28142714251405186215021987084709170a45098409740954021307320531052103210a475b1938273807392539053a7529152a05261325471827152715071954150213270917021707310))).map Grid.toRows)
private def box27658_12_gram51_run0 : Option (Grid 12) := box27658_12_gram51_run0Rows.map Grid.ofRows
private theorem box27658_12_gram51_run0_eq : (box27658_12_gram47_right.bind (run row27658Orientation.signs 32 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152b621502184709170a4509740b54095402130732053103210b296a0b4b284b184b08481939873827380739253905391526132b681b28142714251405186215021987084709170a45098409740954021307320531052103210a475b1938273807392539053a7529152a05261325471827152715071954150213270917021707310)) = box27658_12_gram51_run0 := by decide +kernel

private def box27658_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram51_run0.bind (run row27658Orientation.signs 32 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152b621502184709170a4509740b54095402130732053103210b296a0b4b284b184b08481939873827380739253905391526132b681b28142714251405186215021))).map Grid.toRows)
private def box27658_12_gram51_run32 : Option (Grid 12) := box27658_12_gram51_run32Rows.map Grid.ofRows
private theorem box27658_12_gram51_run32_eq : (box27658_12_gram51_run0.bind (run row27658Orientation.signs 32 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152b621502184709170a4509740b54095402130732053103210b296a0b4b284b184b08481939873827380739253905391526132b681b28142714251405186215021)) = box27658_12_gram51_run32 := by decide +kernel

private def box27658_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram51_run32.bind (run row27658Orientation.signs 30 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152))).map Grid.toRows)
private def box27658_12_gram51_run64 : Option (Grid 12) := box27658_12_gram51_run64Rows.map Grid.ofRows
private theorem box27658_12_gram51_run64_eq : (box27658_12_gram51_run32.bind (run row27658Orientation.signs 30 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152)) = box27658_12_gram51_run64 := by decide +kernel

private theorem box27658_12_gram51_run : box27658_12_gram47_right.bind (run row27658Orientation.signs 94 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152b621502184709170a4509740b54095402130732053103210b296a0b4b284b184b08481939873827380739253905391526132b681b28142714251405186215021987084709170a45098409740954021307320531052103210a475b1938273807392539053a7529152a05261325471827152715071954150213270917021707310) = box27658_12_gram51_run64 :=
  run_from_eq row27658Orientation.signs 32 62 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152b621502184709170a4509740b54095402130732053103210b296a0b4b284b184b08481939873827380739253905391526132b681b28142714251405186215021987084709170a45098409740954021307320531052103210a475b1938273807392539053a7529152a05261325471827152715071954150213270917021707310 box27658_12_gram51_run0_eq (run_from_eq row27658Orientation.signs 32 30 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152b621502184709170a4509740b54095402130732053103210b296a0b4b284b184b08481939873827380739253905391526132b681b28142714251405186215021 box27658_12_gram51_run32_eq (box27658_12_gram51_run64_eq))

def box27658_12_gram51 : Tree 12 := .close 94 0x10a5a165a065a0b4b0a46094b08465939562645263526152605284715271a450954021305310321065baa0b4b0a4b084819398738073925390539152b621502184709170a4509740b54095402130732053103210b296a0b4b284b184b08481939873827380739253905391526132b681b28142714251405186215021987084709170a45098409740954021307320531052103210a475b1938273807392539053a7529152a05261325471827152715071954150213270917021707310
private theorem box27658_12_gram51_checked : box27658_12_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram51_run (by decide +kernel)

def box27658_12_gram47 : Tree 12 := .split 19 0xb2909740954073203210b0848073925390532130732053103210527180713270217095407310 1 7 (-109600109298413) box27658_12_gram48 box27658_12_gram51
private theorem box27658_12_gram47_checked : box27658_12_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram47_run box27658_12_gram47_left_eq box27658_12_gram47_right_eq box27658_12_gram48_checked box27658_12_gram51_checked

def box27658_12_gram45 : Tree 12 := .split 9 0xb0834051b384865350714350507454714071 0 7 (59262220142455) box27658_12_gram46 box27658_12_gram47
private theorem box27658_12_gram45_checked : box27658_12_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram45_run box27658_12_gram45_left_eq box27658_12_gram45_right_eq box27658_12_gram46_checked box27658_12_gram47_checked

private def box27658_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram44_right.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253956261522130732073105310321065bab621502184709740b54021303210b296b284b184b084b19381939873827391739073807392536132b28142517051405150219870847054703270917097409540b14021307320731053103210b3848073705140515021b290435021305210b084b0838273807354715071407132707310))).map Grid.toRows)
private def box27658_12_gram52_run0 : Option (Grid 12) := box27658_12_gram52_run0Rows.map Grid.ofRows
private theorem box27658_12_gram52_run0_eq : (box27658_12_gram44_right.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253956261522130732073105310321065bab621502184709740b54021303210b296b284b184b084b19381939873827391739073807392536132b28142517051405150219870847054703270917097409540b14021307320731053103210b3848073705140515021b290435021305210b084b0838273807354715071407132707310)) = box27658_12_gram52_run0 := by decide +kernel

private def box27658_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram52_run0.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253956261522130732073105310321065bab621502184709740b54021303210b296b284b184b084b19381939873827391739073807392536132b281425170514051))).map Grid.toRows)
private def box27658_12_gram52_run32 : Option (Grid 12) := box27658_12_gram52_run32Rows.map Grid.ofRows
private theorem box27658_12_gram52_run32_eq : (box27658_12_gram52_run0.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253956261522130732073105310321065bab621502184709740b54021303210b296b284b184b084b19381939873827391739073807392536132b281425170514051)) = box27658_12_gram52_run32 := by decide +kernel

private def box27658_12_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram52_run32.bind (run row27658Orientation.signs 17 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253))).map Grid.toRows)
private def box27658_12_gram52_run64 : Option (Grid 12) := box27658_12_gram52_run64Rows.map Grid.ofRows
private theorem box27658_12_gram52_run64_eq : (box27658_12_gram52_run32.bind (run row27658Orientation.signs 17 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253)) = box27658_12_gram52_run64 := by decide +kernel

private theorem box27658_12_gram52_run : box27658_12_gram44_right.bind (run row27658Orientation.signs 81 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253956261522130732073105310321065bab621502184709740b54021303210b296b284b184b084b19381939873827391739073807392536132b28142517051405150219870847054703270917097409540b14021307320731053103210b3848073705140515021b290435021305210b084b0838273807354715071407132707310) = box27658_12_gram52_run64 :=
  run_from_eq row27658Orientation.signs 32 49 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253956261522130732073105310321065bab621502184709740b54021303210b296b284b184b084b19381939873827391739073807392536132b28142517051405150219870847054703270917097409540b14021307320731053103210b3848073705140515021b290435021305210b084b0838273807354715071407132707310 box27658_12_gram52_run0_eq (run_from_eq row27658Orientation.signs 32 17 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253956261522130732073105310321065bab621502184709740b54021303210b296b284b184b084b19381939873827391739073807392536132b281425170514051 box27658_12_gram52_run32_eq (box27658_12_gram52_run64_eq))

def box27658_12_gram52 : Tree 12 := .close 81 0xb1a2b18282b1b281827121303210b296a2659265a165b18481939873957391739253956261522130732073105310321065bab621502184709740b54021303210b296b284b184b084b19381939873827391739073807392536132b28142517051405150219870847054703270917097409540b14021307320731053103210b3848073705140515021b290435021305210b084b0838273807354715071407132707310
private theorem box27658_12_gram52_checked : box27658_12_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram52_run (by decide +kernel)

def box27658_12_gram44 : Tree 12 := .split 10 0x8073507353215021213073203210213032707310 1 7 (-104065979444149) box27658_12_gram45 box27658_12_gram52
private theorem box27658_12_gram44_checked : box27658_12_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram44_run box27658_12_gram44_left_eq box27658_12_gram44_right_eq box27658_12_gram45_checked box27658_12_gram52_checked

def box27658_12_gram42 : Tree 12 := .split 0 0x0 0 7 (48370867256456) box27658_12_gram43 box27658_12_gram44
private theorem box27658_12_gram42_checked : box27658_12_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram42_run box27658_12_gram42_left_eq box27658_12_gram42_right_eq box27658_12_gram43_checked box27658_12_gram44_checked

private def box27658_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram41_right.bind (run row27658Orientation.signs 6 0x307173203210213032707310))).map Grid.toRows)
private def box27658_12_gram53_run0 : Option (Grid 12) := box27658_12_gram53_run0Rows.map Grid.ofRows
private theorem box27658_12_gram53_run0_eq : (box27658_12_gram41_right.bind (run row27658Orientation.signs 6 0x307173203210213032707310)) = box27658_12_gram53_run0 := by decide +kernel

private theorem box27658_12_gram53_run : box27658_12_gram41_right.bind (run row27658Orientation.signs 6 0x307173203210213032707310) = box27658_12_gram53_run0 :=
  box27658_12_gram53_run0_eq

def box27658_12_gram53 : Tree 12 := .close 6 0x307173203210213032707310
private theorem box27658_12_gram53_checked : box27658_12_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram53_run (by decide +kernel)

def box27658_12_gram41 : Tree 12 := .split 7 0x3210213032102130321021303270 1 7 (-92997719735622) box27658_12_gram42 box27658_12_gram53
theorem box27658_12_gram41_checked : box27658_12_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram41_run box27658_12_gram41_left_eq box27658_12_gram41_right_eq box27658_12_gram42_checked box27658_12_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
