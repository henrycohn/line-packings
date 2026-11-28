module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram719_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_15_gram720_run0 : Option (Grid 12) := box27686_15_gram720_run0Rows.map Grid.ofRows
private theorem box27686_15_gram720_run0_eq : (box27686_15_gram719_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_15_gram720_run0 := by decide +kernel

private theorem box27686_15_gram720_run : box27686_15_gram719_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_15_gram720_run0 :=
  box27686_15_gram720_run0_eq

private def box27686_15_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram720_run0 0 0 1 7 (-44820424855727) false).map Grid.toRows)
private def box27686_15_gram720_left : Option (Grid 12) := box27686_15_gram720_leftRows.map Grid.ofRows
private theorem box27686_15_gram720_left_eq : splitChild? row27686Orientation.signs box27686_15_gram720_run0 0 0 1 7 (-44820424855727) false = box27686_15_gram720_left := by decide +kernel

private def box27686_15_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram720_run0 0 0 1 7 (-44820424855727) true).map Grid.toRows)
private def box27686_15_gram720_right : Option (Grid 12) := box27686_15_gram720_rightRows.map Grid.ofRows
private theorem box27686_15_gram720_right_eq : splitChild? row27686Orientation.signs box27686_15_gram720_run0 0 0 1 7 (-44820424855727) true = box27686_15_gram720_right := by decide +kernel

private def box27686_15_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram720_left.bind (run row27686Orientation.signs 23 0x8174817387a1849081939173408198719731903184909180981091749783984084a78493807387a1a47143717031))).map Grid.toRows)
private def box27686_15_gram721_run0 : Option (Grid 12) := box27686_15_gram721_run0Rows.map Grid.ofRows
private theorem box27686_15_gram721_run0_eq : (box27686_15_gram720_left.bind (run row27686Orientation.signs 23 0x8174817387a1849081939173408198719731903184909180981091749783984084a78493807387a1a47143717031)) = box27686_15_gram721_run0 := by decide +kernel

private theorem box27686_15_gram721_run : box27686_15_gram720_left.bind (run row27686Orientation.signs 23 0x8174817387a1849081939173408198719731903184909180981091749783984084a78493807387a1a47143717031) = box27686_15_gram721_run0 :=
  box27686_15_gram721_run0_eq

def box27686_15_gram721 : Tree 12 := .close 23 0x8174817387a1849081939173408198719731903184909180981091749783984084a78493807387a1a47143717031
private theorem box27686_15_gram721_checked : box27686_15_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram720_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram721_run (by decide +kernel)

private theorem box27686_15_gram722_run : box27686_15_gram720_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram720_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram720_right

private def box27686_15_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram720_right 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram722_left : Option (Grid 12) := box27686_15_gram722_leftRows.map Grid.ofRows
private theorem box27686_15_gram722_left_eq : splitChild? row27686Orientation.signs box27686_15_gram720_right 0 0 1 10 (44820424855727) false = box27686_15_gram722_left := by decide +kernel

private def box27686_15_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram720_right 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram722_right : Option (Grid 12) := box27686_15_gram722_rightRows.map Grid.ofRows
private theorem box27686_15_gram722_right_eq : splitChild? row27686Orientation.signs box27686_15_gram720_right 0 0 1 10 (44820424855727) true = box27686_15_gram722_right := by decide +kernel

private def box27686_15_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram722_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_15_gram723_run0 : Option (Grid 12) := box27686_15_gram723_run0Rows.map Grid.ofRows
private theorem box27686_15_gram723_run0_eq : (box27686_15_gram722_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_15_gram723_run0 := by decide +kernel

private theorem box27686_15_gram723_run : box27686_15_gram722_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_15_gram723_run0 :=
  box27686_15_gram723_run0_eq

private def box27686_15_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram723_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram723_left : Option (Grid 12) := box27686_15_gram723_leftRows.map Grid.ofRows
private theorem box27686_15_gram723_left_eq : splitChild? row27686Orientation.signs box27686_15_gram723_run0 0 0 3 7 (75275052380290) false = box27686_15_gram723_left := by decide +kernel

private def box27686_15_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram723_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram723_right : Option (Grid 12) := box27686_15_gram723_rightRows.map Grid.ofRows
private theorem box27686_15_gram723_right_eq : splitChild? row27686Orientation.signs box27686_15_gram723_run0 0 0 3 7 (75275052380290) true = box27686_15_gram723_right := by decide +kernel

private def box27686_15_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram723_left.bind (run row27686Orientation.signs 19 0x21303210637221303210217398302130321084a78173217387a1213032108173217380737031))).map Grid.toRows)
private def box27686_15_gram724_run0 : Option (Grid 12) := box27686_15_gram724_run0Rows.map Grid.ofRows
private theorem box27686_15_gram724_run0_eq : (box27686_15_gram723_left.bind (run row27686Orientation.signs 19 0x21303210637221303210217398302130321084a78173217387a1213032108173217380737031)) = box27686_15_gram724_run0 := by decide +kernel

private theorem box27686_15_gram724_run : box27686_15_gram723_left.bind (run row27686Orientation.signs 19 0x21303210637221303210217398302130321084a78173217387a1213032108173217380737031) = box27686_15_gram724_run0 :=
  box27686_15_gram724_run0_eq

private def box27686_15_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram724_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram724_left : Option (Grid 12) := box27686_15_gram724_leftRows.map Grid.ofRows
private theorem box27686_15_gram724_left_eq : splitChild? row27686Orientation.signs box27686_15_gram724_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram724_left := by decide +kernel

private def box27686_15_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram724_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram724_right : Option (Grid 12) := box27686_15_gram724_rightRows.map Grid.ofRows
private theorem box27686_15_gram724_right_eq : splitChild? row27686Orientation.signs box27686_15_gram724_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram724_right := by decide +kernel

private def box27686_15_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram724_left.bind (run row27686Orientation.signs 11 0x917497839183917398719731918091749783817387a1))).map Grid.toRows)
private def box27686_15_gram725_run0 : Option (Grid 12) := box27686_15_gram725_run0Rows.map Grid.ofRows
private theorem box27686_15_gram725_run0_eq : (box27686_15_gram724_left.bind (run row27686Orientation.signs 11 0x917497839183917398719731918091749783817387a1)) = box27686_15_gram725_run0 := by decide +kernel

private theorem box27686_15_gram725_run : box27686_15_gram724_left.bind (run row27686Orientation.signs 11 0x917497839183917398719731918091749783817387a1) = box27686_15_gram725_run0 :=
  box27686_15_gram725_run0_eq

def box27686_15_gram725 : Tree 12 := .close 11 0x917497839183917398719731918091749783817387a1
private theorem box27686_15_gram725_checked : box27686_15_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram724_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram725_run (by decide +kernel)

private def box27686_15_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram724_right.bind (run row27686Orientation.signs 32 0x82b6b285867382735263b253637276323210638782b6b5865286b2536372763286402130321063a8b586528664a5857382735273a653637260724081a6715371854184908640213032106187608764a58073a65376536372607287a184a140815471849021303210b3a8817321738073765387a175a184a1a471a3715371407175417031))).map Grid.toRows)
private def box27686_15_gram726_run0 : Option (Grid 12) := box27686_15_gram726_run0Rows.map Grid.ofRows
private theorem box27686_15_gram726_run0_eq : (box27686_15_gram724_right.bind (run row27686Orientation.signs 32 0x82b6b285867382735263b253637276323210638782b6b5865286b2536372763286402130321063a8b586528664a5857382735273a653637260724081a6715371854184908640213032106187608764a58073a65376536372607287a184a140815471849021303210b3a8817321738073765387a175a184a1a471a3715371407175417031)) = box27686_15_gram726_run0 := by decide +kernel

private def box27686_15_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram726_run0.bind (run row27686Orientation.signs 32 0x82b6b285867382735263b253637276323210638782b6b5865286b2536372763286402130321063a8b586528664a5857382735273a653637260724081a671537185418490))).map Grid.toRows)
private def box27686_15_gram726_run32 : Option (Grid 12) := box27686_15_gram726_run32Rows.map Grid.ofRows
private theorem box27686_15_gram726_run32_eq : (box27686_15_gram726_run0.bind (run row27686Orientation.signs 32 0x82b6b285867382735263b253637276323210638782b6b5865286b2536372763286402130321063a8b586528664a5857382735273a653637260724081a671537185418490)) = box27686_15_gram726_run32 := by decide +kernel

private def box27686_15_gram726_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram726_run32.bind (run row27686Orientation.signs 2 0x82b6b285))).map Grid.toRows)
private def box27686_15_gram726_run64 : Option (Grid 12) := box27686_15_gram726_run64Rows.map Grid.ofRows
private theorem box27686_15_gram726_run64_eq : (box27686_15_gram726_run32.bind (run row27686Orientation.signs 2 0x82b6b285)) = box27686_15_gram726_run64 := by decide +kernel

private theorem box27686_15_gram726_run : box27686_15_gram724_right.bind (run row27686Orientation.signs 66 0x82b6b285867382735263b253637276323210638782b6b5865286b2536372763286402130321063a8b586528664a5857382735273a653637260724081a6715371854184908640213032106187608764a58073a65376536372607287a184a140815471849021303210b3a8817321738073765387a175a184a1a471a3715371407175417031) = box27686_15_gram726_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x82b6b285867382735263b253637276323210638782b6b5865286b2536372763286402130321063a8b586528664a5857382735273a653637260724081a6715371854184908640213032106187608764a58073a65376536372607287a184a140815471849021303210b3a8817321738073765387a175a184a1a471a3715371407175417031 box27686_15_gram726_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x82b6b285867382735263b253637276323210638782b6b5865286b2536372763286402130321063a8b586528664a5857382735273a653637260724081a671537185418490 box27686_15_gram726_run32_eq (box27686_15_gram726_run64_eq))

def box27686_15_gram726 : Tree 12 := .close 66 0x82b6b285867382735263b253637276323210638782b6b5865286b2536372763286402130321063a8b586528664a5857382735273a653637260724081a6715371854184908640213032106187608764a58073a65376536372607287a184a140815471849021303210b3a8817321738073765387a175a184a1a471a3715371407175417031
private theorem box27686_15_gram726_checked : box27686_15_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram726_run (by decide +kernel)

def box27686_15_gram724 : Tree 12 := .split 19 0x21303210637221303210217398302130321084a78173217387a1213032108173217380737031 1 7 (-33254500174424) box27686_15_gram725 box27686_15_gram726
private theorem box27686_15_gram724_checked : box27686_15_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram724_run box27686_15_gram724_left_eq box27686_15_gram724_right_eq box27686_15_gram725_checked box27686_15_gram726_checked

private def box27686_15_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram723_right.bind (run row27686Orientation.signs 9 0x63729830817380737653637287a132707031))).map Grid.toRows)
private def box27686_15_gram727_run0 : Option (Grid 12) := box27686_15_gram727_run0Rows.map Grid.ofRows
private theorem box27686_15_gram727_run0_eq : (box27686_15_gram723_right.bind (run row27686Orientation.signs 9 0x63729830817380737653637287a132707031)) = box27686_15_gram727_run0 := by decide +kernel

private theorem box27686_15_gram727_run : box27686_15_gram723_right.bind (run row27686Orientation.signs 9 0x63729830817380737653637287a132707031) = box27686_15_gram727_run0 :=
  box27686_15_gram727_run0_eq

private def box27686_15_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram727_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram727_left : Option (Grid 12) := box27686_15_gram727_leftRows.map Grid.ofRows
private theorem box27686_15_gram727_left_eq : splitChild? row27686Orientation.signs box27686_15_gram727_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram727_left := by decide +kernel

private def box27686_15_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram727_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram727_right : Option (Grid 12) := box27686_15_gram727_rightRows.map Grid.ofRows
private theorem box27686_15_gram727_right_eq : splitChild? row27686Orientation.signs box27686_15_gram727_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram727_right := by decide +kernel

private def box27686_15_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram727_left.bind (run row27686Orientation.signs 11 0x917497839183817387a1987197319180917497838173))).map Grid.toRows)
private def box27686_15_gram728_run0 : Option (Grid 12) := box27686_15_gram728_run0Rows.map Grid.ofRows
private theorem box27686_15_gram728_run0_eq : (box27686_15_gram727_left.bind (run row27686Orientation.signs 11 0x917497839183817387a1987197319180917497838173)) = box27686_15_gram728_run0 := by decide +kernel

private theorem box27686_15_gram728_run : box27686_15_gram727_left.bind (run row27686Orientation.signs 11 0x917497839183817387a1987197319180917497838173) = box27686_15_gram728_run0 :=
  box27686_15_gram728_run0_eq

def box27686_15_gram728 : Tree 12 := .close 11 0x917497839183817387a1987197319180917497838173
private theorem box27686_15_gram728_checked : box27686_15_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram727_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram728_run (by decide +kernel)

private def box27686_15_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram727_right.bind (run row27686Orientation.signs 32 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b586528664a5b08385738073a6536072763287a184a140818541849063709840864063a8608764a5827381738073a6537653408163708640608764a5a6537653607287a184a1537175418490637084a760875273817380737653607287a1547153716370327063203210b3a8817321737653607287a175a1a471a3715371407175417031))).map Grid.toRows)
private def box27686_15_gram729_run0 : Option (Grid 12) := box27686_15_gram729_run0Rows.map Grid.ofRows
private theorem box27686_15_gram729_run0_eq : (box27686_15_gram727_right.bind (run row27686Orientation.signs 32 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b586528664a5b08385738073a6536072763287a184a140818541849063709840864063a8608764a5827381738073a6537653408163708640608764a5a6537653607287a184a1537175418490637084a760875273817380737653607287a1547153716370327063203210b3a8817321737653607287a175a1a471a3715371407175417031)) = box27686_15_gram729_run0 := by decide +kernel

private def box27686_15_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram729_run0.bind (run row27686Orientation.signs 32 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b586528664a5b08385738073a6536072763287a184a140818541849063709840864063a8608764a5827381738073a6537653408163708640608764a5a6537653607287a1))).map Grid.toRows)
private def box27686_15_gram729_run32 : Option (Grid 12) := box27686_15_gram729_run32Rows.map Grid.ofRows
private theorem box27686_15_gram729_run32_eq : (box27686_15_gram729_run0.bind (run row27686Orientation.signs 32 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b586528664a5b08385738073a6536072763287a184a140818541849063709840864063a8608764a5827381738073a6537653408163708640608764a5a6537653607287a1)) = box27686_15_gram729_run32 := by decide +kernel

private def box27686_15_gram729_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram729_run32.bind (run row27686Orientation.signs 22 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b5865286))).map Grid.toRows)
private def box27686_15_gram729_run64 : Option (Grid 12) := box27686_15_gram729_run64Rows.map Grid.ofRows
private theorem box27686_15_gram729_run64_eq : (box27686_15_gram729_run32.bind (run row27686Orientation.signs 22 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b5865286)) = box27686_15_gram729_run64 := by decide +kernel

private theorem box27686_15_gram729_run : box27686_15_gram727_right.bind (run row27686Orientation.signs 86 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b586528664a5b08385738073a6536072763287a184a140818541849063709840864063a8608764a5827381738073a6537653408163708640608764a5a6537653607287a184a1537175418490637084a760875273817380737653607287a1547153716370327063203210b3a8817321737653607287a175a1a471a3715371407175417031) = box27686_15_gram729_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b586528664a5b08385738073a6536072763287a184a140818541849063709840864063a8608764a5827381738073a6537653408163708640608764a5a6537653607287a184a1537175418490637084a760875273817380737653607287a1547153716370327063203210b3a8817321737653607287a175a1a471a3715371407175417031 box27686_15_gram729_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b586528664a5b08385738073a6536072763287a184a140818541849063709840864063a8608764a5827381738073a6537653408163708640608764a5a6537653607287a1 box27686_15_gram729_run32_eq (box27686_15_gram729_run64_eq))

def box27686_15_gram729 : Tree 12 := .close 86 0x40b9b062b4806087b2536072b0627632408163876087b5865286b253607276326370864063876087b586528664a5b08385738073a6536072763287a184a140818541849063709840864063a8608764a5827381738073a6537653408163708640608764a5a6537653607287a184a1537175418490637084a760875273817380737653607287a1547153716370327063203210b3a8817321737653607287a175a1a471a3715371407175417031
private theorem box27686_15_gram729_checked : box27686_15_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram727_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram729_run (by decide +kernel)

def box27686_15_gram727 : Tree 12 := .split 9 0x63729830817380737653637287a132707031 1 7 (-33254500174424) box27686_15_gram728 box27686_15_gram729
private theorem box27686_15_gram727_checked : box27686_15_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram723_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram727_run box27686_15_gram727_left_eq box27686_15_gram727_right_eq box27686_15_gram728_checked box27686_15_gram729_checked

def box27686_15_gram723 : Tree 12 := .split 2 0x75a1a471 3 7 (75275052380290) box27686_15_gram724 box27686_15_gram727
private theorem box27686_15_gram723_checked : box27686_15_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram722_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram723_run box27686_15_gram723_left_eq box27686_15_gram723_right_eq box27686_15_gram724_checked box27686_15_gram727_checked

private theorem box27686_15_gram730_run : box27686_15_gram722_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram722_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram722_right

private def box27686_15_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram722_right 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram730_left : Option (Grid 12) := box27686_15_gram730_leftRows.map Grid.ofRows
private theorem box27686_15_gram730_left_eq : splitChild? row27686Orientation.signs box27686_15_gram722_right 0 0 3 7 (75275052380290) false = box27686_15_gram730_left := by decide +kernel

private def box27686_15_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram722_right 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram730_right : Option (Grid 12) := box27686_15_gram730_rightRows.map Grid.ofRows
private theorem box27686_15_gram730_right_eq : splitChild? row27686Orientation.signs box27686_15_gram722_right 0 0 3 7 (75275052380290) true = box27686_15_gram730_right := by decide +kernel

private def box27686_15_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram730_left.bind (run row27686Orientation.signs 16 0x321021303210978321739830213032102173807387a121303210817321737031))).map Grid.toRows)
private def box27686_15_gram731_run0 : Option (Grid 12) := box27686_15_gram731_run0Rows.map Grid.ofRows
private theorem box27686_15_gram731_run0_eq : (box27686_15_gram730_left.bind (run row27686Orientation.signs 16 0x321021303210978321739830213032102173807387a121303210817321737031)) = box27686_15_gram731_run0 := by decide +kernel

private theorem box27686_15_gram731_run : box27686_15_gram730_left.bind (run row27686Orientation.signs 16 0x321021303210978321739830213032102173807387a121303210817321737031) = box27686_15_gram731_run0 :=
  box27686_15_gram731_run0_eq

private def box27686_15_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram731_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram731_left : Option (Grid 12) := box27686_15_gram731_leftRows.map Grid.ofRows
private theorem box27686_15_gram731_left_eq : splitChild? row27686Orientation.signs box27686_15_gram731_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram731_left := by decide +kernel

private def box27686_15_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram731_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram731_right : Option (Grid 12) := box27686_15_gram731_rightRows.map Grid.ofRows
private theorem box27686_15_gram731_right_eq : splitChild? row27686Orientation.signs box27686_15_gram731_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram731_right := by decide +kernel

private def box27686_15_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram731_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a181939871973191749173))).map Grid.toRows)
private def box27686_15_gram732_run0 : Option (Grid 12) := box27686_15_gram732_run0Rows.map Grid.ofRows
private theorem box27686_15_gram732_run0_eq : (box27686_15_gram731_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a181939871973191749173)) = box27686_15_gram732_run0 := by decide +kernel

private theorem box27686_15_gram732_run : box27686_15_gram731_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a181939871973191749173) = box27686_15_gram732_run0 :=
  box27686_15_gram732_run0_eq

def box27686_15_gram732 : Tree 12 := .close 14 0x9871974171949174819397839183817387a181939871973191749173
private theorem box27686_15_gram732_checked : box27686_15_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram731_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram732_run (by decide +kernel)

private def box27686_15_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram731_right.bind (run row27686Orientation.signs 19 0x8173637232107653637287a185712130321081732130321076536372537121303210217375a1))).map Grid.toRows)
private def box27686_15_gram733_run0 : Option (Grid 12) := box27686_15_gram733_run0Rows.map Grid.ofRows
private theorem box27686_15_gram733_run0_eq : (box27686_15_gram731_right.bind (run row27686Orientation.signs 19 0x8173637232107653637287a185712130321081732130321076536372537121303210217375a1)) = box27686_15_gram733_run0 := by decide +kernel

private theorem box27686_15_gram733_run : box27686_15_gram731_right.bind (run row27686Orientation.signs 19 0x8173637232107653637287a185712130321081732130321076536372537121303210217375a1) = box27686_15_gram733_run0 :=
  box27686_15_gram733_run0_eq

private def box27686_15_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram733_run0 0 0 1 10 (56386349537030) false).map Grid.toRows)
private def box27686_15_gram733_left : Option (Grid 12) := box27686_15_gram733_leftRows.map Grid.ofRows
private theorem box27686_15_gram733_left_eq : splitChild? row27686Orientation.signs box27686_15_gram733_run0 0 0 1 10 (56386349537030) false = box27686_15_gram733_left := by decide +kernel

private def box27686_15_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram733_run0 0 0 1 10 (56386349537030) true).map Grid.toRows)
private def box27686_15_gram733_right : Option (Grid 12) := box27686_15_gram733_rightRows.map Grid.ofRows
private theorem box27686_15_gram733_right_eq : splitChild? row27686Orientation.signs box27686_15_gram733_run0 0 0 1 10 (56386349537030) true = box27686_15_gram733_right := by decide +kernel

private def box27686_15_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram733_left.bind (run row27686Orientation.signs 28 0x82b6b285826586735263b2536352763263a8b58652868673a653635276325371b3a863a886a5a685857382735273a65387a185a175a1a371))).map Grid.toRows)
private def box27686_15_gram734_run0 : Option (Grid 12) := box27686_15_gram734_run0Rows.map Grid.ofRows
private theorem box27686_15_gram734_run0_eq : (box27686_15_gram733_left.bind (run row27686Orientation.signs 28 0x82b6b285826586735263b2536352763263a8b58652868673a653635276325371b3a863a886a5a685857382735273a65387a185a175a1a371)) = box27686_15_gram734_run0 := by decide +kernel

private theorem box27686_15_gram734_run : box27686_15_gram733_left.bind (run row27686Orientation.signs 28 0x82b6b285826586735263b2536352763263a8b58652868673a653635276325371b3a863a886a5a685857382735273a65387a185a175a1a371) = box27686_15_gram734_run0 :=
  box27686_15_gram734_run0_eq

def box27686_15_gram734 : Tree 12 := .close 28 0x82b6b285826586735263b2536352763263a8b58652868673a653635276325371b3a863a886a5a685857382735273a65387a185a175a1a371
private theorem box27686_15_gram734_checked : box27686_15_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram733_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram734_run (by decide +kernel)

private def box27686_15_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram733_right.bind (run row27686Orientation.signs 22 0x856286525286826586738573827352736352763287a185a16371537161a5a68585735273817387a185a175a1))).map Grid.toRows)
private def box27686_15_gram735_run0 : Option (Grid 12) := box27686_15_gram735_run0Rows.map Grid.ofRows
private theorem box27686_15_gram735_run0_eq : (box27686_15_gram733_right.bind (run row27686Orientation.signs 22 0x856286525286826586738573827352736352763287a185a16371537161a5a68585735273817387a185a175a1)) = box27686_15_gram735_run0 := by decide +kernel

private theorem box27686_15_gram735_run : box27686_15_gram733_right.bind (run row27686Orientation.signs 22 0x856286525286826586738573827352736352763287a185a16371537161a5a68585735273817387a185a175a1) = box27686_15_gram735_run0 :=
  box27686_15_gram735_run0_eq

def box27686_15_gram735 : Tree 12 := .close 22 0x856286525286826586738573827352736352763287a185a16371537161a5a68585735273817387a185a175a1
private theorem box27686_15_gram735_checked : box27686_15_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram733_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram735_run (by decide +kernel)

def box27686_15_gram733 : Tree 12 := .split 19 0x8173637232107653637287a185712130321081732130321076536372537121303210217375a1 1 10 (56386349537030) box27686_15_gram734 box27686_15_gram735
private theorem box27686_15_gram733_checked : box27686_15_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram731_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram733_run box27686_15_gram733_left_eq box27686_15_gram733_right_eq box27686_15_gram734_checked box27686_15_gram735_checked

def box27686_15_gram731 : Tree 12 := .split 16 0x321021303210978321739830213032102173807387a121303210817321737031 1 7 (-33254500174424) box27686_15_gram732 box27686_15_gram733
private theorem box27686_15_gram731_checked : box27686_15_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram730_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram731_run box27686_15_gram731_left_eq box27686_15_gram731_right_eq box27686_15_gram732_checked box27686_15_gram733_checked

private def box27686_15_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram730_right.bind (run row27686Orientation.signs 5 0x97839830807387a17031))).map Grid.toRows)
private def box27686_15_gram736_run0 : Option (Grid 12) := box27686_15_gram736_run0Rows.map Grid.ofRows
private theorem box27686_15_gram736_run0_eq : (box27686_15_gram730_right.bind (run row27686Orientation.signs 5 0x97839830807387a17031)) = box27686_15_gram736_run0 := by decide +kernel

private theorem box27686_15_gram736_run : box27686_15_gram730_right.bind (run row27686Orientation.signs 5 0x97839830807387a17031) = box27686_15_gram736_run0 :=
  box27686_15_gram736_run0_eq

private def box27686_15_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram736_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram736_left : Option (Grid 12) := box27686_15_gram736_leftRows.map Grid.ofRows
private theorem box27686_15_gram736_left_eq : splitChild? row27686Orientation.signs box27686_15_gram736_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram736_left := by decide +kernel

private def box27686_15_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram736_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram736_right : Option (Grid 12) := box27686_15_gram736_rightRows.map Grid.ofRows
private theorem box27686_15_gram736_right_eq : splitChild? row27686Orientation.signs box27686_15_gram736_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram736_right := by decide +kernel

private def box27686_15_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram736_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198719731873191748193978391839871973191749173817387a1))).map Grid.toRows)
private def box27686_15_gram737_run0 : Option (Grid 12) := box27686_15_gram737_run0Rows.map Grid.ofRows
private theorem box27686_15_gram737_run0_eq : (box27686_15_gram736_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198719731873191748193978391839871973191749173817387a1)) = box27686_15_gram737_run0 := by decide +kernel

private theorem box27686_15_gram737_run : box27686_15_gram736_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198719731873191748193978391839871973191749173817387a1) = box27686_15_gram737_run0 :=
  box27686_15_gram737_run0_eq

def box27686_15_gram737 : Tree 12 := .close 18 0x917497839183817387a198719731873191748193978391839871973191749173817387a1
private theorem box27686_15_gram737_checked : box27686_15_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram737_run (by decide +kernel)

private def box27686_15_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram736_right.bind (run row27686Orientation.signs 13 0x60728571817321737653637287a153713270817375a140717031))).map Grid.toRows)
private def box27686_15_gram738_run0 : Option (Grid 12) := box27686_15_gram738_run0Rows.map Grid.ofRows
private theorem box27686_15_gram738_run0_eq : (box27686_15_gram736_right.bind (run row27686Orientation.signs 13 0x60728571817321737653637287a153713270817375a140717031)) = box27686_15_gram738_run0 := by decide +kernel

private theorem box27686_15_gram738_run : box27686_15_gram736_right.bind (run row27686Orientation.signs 13 0x60728571817321737653637287a153713270817375a140717031) = box27686_15_gram738_run0 :=
  box27686_15_gram738_run0_eq

private def box27686_15_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram738_run0 0 0 1 10 (56386349537030) false).map Grid.toRows)
private def box27686_15_gram738_left : Option (Grid 12) := box27686_15_gram738_leftRows.map Grid.ofRows
private theorem box27686_15_gram738_left_eq : splitChild? row27686Orientation.signs box27686_15_gram738_run0 0 0 1 10 (56386349537030) false = box27686_15_gram738_left := by decide +kernel

private def box27686_15_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram738_run0 0 0 1 10 (56386349537030) true).map Grid.toRows)
private def box27686_15_gram738_right : Option (Grid 12) := box27686_15_gram738_rightRows.map Grid.ofRows
private theorem box27686_15_gram738_right_eq : splitChild? row27686Orientation.signs box27686_15_gram738_run0 0 0 1 10 (56386349537030) true = box27686_15_gram738_right := by decide +kernel

private def box27686_15_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram738_left.bind (run row27686Orientation.signs 32 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a195416370984096b863875286918386738573827391738173807360726352763287a184a140818490984063a85286a68597838573827381738073a653635287a185a184a140819840864064a5527381738073a6536372607287a184a1537164518490983061a5a68584758573847381738073765387a185a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_15_gram739_run0 : Option (Grid 12) := box27686_15_gram739_run0Rows.map Grid.ofRows
private theorem box27686_15_gram739_run0_eq : (box27686_15_gram738_left.bind (run row27686Orientation.signs 32 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a195416370984096b863875286918386738573827391738173807360726352763287a184a140818490984063a85286a68597838573827381738073a653635287a185a184a140819840864064a5527381738073a6536372607287a184a1537164518490983061a5a68584758573847381738073765387a185a175a154a1a471a3716320)) = box27686_15_gram739_run0 := by decide +kernel

private def box27686_15_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram739_run0.bind (run row27686Orientation.signs 32 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a195416370984096b863875286918386738573827391738173807360726352763287a184a140818490984063a85286a68597838573827381738073a653635287a185a1))).map Grid.toRows)
private def box27686_15_gram739_run32 : Option (Grid 12) := box27686_15_gram739_run32Rows.map Grid.ofRows
private theorem box27686_15_gram739_run32_eq : (box27686_15_gram739_run0.bind (run row27686Orientation.signs 32 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a195416370984096b863875286918386738573827391738173807360726352763287a184a140818490984063a85286a68597838573827381738073a653635287a185a1)) = box27686_15_gram739_run32 := by decide +kernel

private def box27686_15_gram739_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram739_run32.bind (run row27686Orientation.signs 20 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a19541))).map Grid.toRows)
private def box27686_15_gram739_run64 : Option (Grid 12) := box27686_15_gram739_run64Rows.map Grid.ofRows
private theorem box27686_15_gram739_run64_eq : (box27686_15_gram739_run32.bind (run row27686Orientation.signs 20 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a19541)) = box27686_15_gram739_run64 := by decide +kernel

private theorem box27686_15_gram739_run : box27686_15_gram738_left.bind (run row27686Orientation.signs 84 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a195416370984096b863875286918386738573827391738173807360726352763287a184a140818490984063a85286a68597838573827381738073a653635287a185a184a140819840864064a5527381738073a6536372607287a184a1537164518490983061a5a68584758573847381738073765387a185a175a154a1a471a3716320) = box27686_15_gram739_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a195416370984096b863875286918386738573827391738173807360726352763287a184a140818490984063a85286a68597838573827381738073a653635287a185a184a140819840864064a5527381738073a6536372607287a184a1537164518490983061a5a68584758573847381738073765387a185a175a154a1a471a3716320 box27686_15_gram739_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a195416370984096b863875286918386738573827391738173807360726352763287a184a140818490984063a85286a68597838573827381738073a653635287a185a1 box27686_15_gram739_run32_eq (box27686_15_gram739_run64_eq))

def box27686_15_gram739 : Tree 12 := .close 84 0x608260727062768160818671826186b996b86187608798b661758265867396536352763287a195416370984096b863875286918386738573827391738173807360726352763287a184a140818490984063a85286a68597838573827381738073a653635287a185a184a140819840864064a5527381738073a6536372607287a184a1537164518490983061a5a68584758573847381738073765387a185a175a154a1a471a3716320
private theorem box27686_15_gram739_checked : box27686_15_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram738_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram739_run (by decide +kernel)

private def box27686_15_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram738_right.bind (run row27686Orientation.signs 32 0x826186b996b8618798b661757632967186716371984096b863876187867561759783763287a185a184a14081984063a88673827381737632408163a8849086408073a65376536072635287a184a1408164518490984064a561a5a6858573527381738073a653765387a185a184a154715371849084a7817387a175a1a471a3716320))).map Grid.toRows)
private def box27686_15_gram740_run0 : Option (Grid 12) := box27686_15_gram740_run0Rows.map Grid.ofRows
private theorem box27686_15_gram740_run0_eq : (box27686_15_gram738_right.bind (run row27686Orientation.signs 32 0x826186b996b8618798b661757632967186716371984096b863876187867561759783763287a185a184a14081984063a88673827381737632408163a8849086408073a65376536072635287a184a1408164518490984064a561a5a6858573527381738073a653765387a185a184a154715371849084a7817387a175a1a471a3716320)) = box27686_15_gram740_run0 := by decide +kernel

private def box27686_15_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram740_run0.bind (run row27686Orientation.signs 32 0x826186b996b8618798b661757632967186716371984096b863876187867561759783763287a185a184a14081984063a88673827381737632408163a8849086408073))).map Grid.toRows)
private def box27686_15_gram740_run32 : Option (Grid 12) := box27686_15_gram740_run32Rows.map Grid.ofRows
private theorem box27686_15_gram740_run32_eq : (box27686_15_gram740_run0.bind (run row27686Orientation.signs 32 0x826186b996b8618798b661757632967186716371984096b863876187867561759783763287a185a184a14081984063a88673827381737632408163a8849086408073)) = box27686_15_gram740_run32 := by decide +kernel

private def box27686_15_gram740_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram740_run32.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_15_gram740_run64 : Option (Grid 12) := box27686_15_gram740_run64Rows.map Grid.ofRows
private theorem box27686_15_gram740_run64_eq : (box27686_15_gram740_run32.bind (run row27686Orientation.signs 1 0x8261)) = box27686_15_gram740_run64 := by decide +kernel

private theorem box27686_15_gram740_run : box27686_15_gram738_right.bind (run row27686Orientation.signs 65 0x826186b996b8618798b661757632967186716371984096b863876187867561759783763287a185a184a14081984063a88673827381737632408163a8849086408073a65376536072635287a184a1408164518490984064a561a5a6858573527381738073a653765387a185a184a154715371849084a7817387a175a1a471a3716320) = box27686_15_gram740_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x826186b996b8618798b661757632967186716371984096b863876187867561759783763287a185a184a14081984063a88673827381737632408163a8849086408073a65376536072635287a184a1408164518490984064a561a5a6858573527381738073a653765387a185a184a154715371849084a7817387a175a1a471a3716320 box27686_15_gram740_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x826186b996b8618798b661757632967186716371984096b863876187867561759783763287a185a184a14081984063a88673827381737632408163a8849086408073 box27686_15_gram740_run32_eq (box27686_15_gram740_run64_eq))

def box27686_15_gram740 : Tree 12 := .close 65 0x826186b996b8618798b661757632967186716371984096b863876187867561759783763287a185a184a14081984063a88673827381737632408163a8849086408073a65376536072635287a184a1408164518490984064a561a5a6858573527381738073a653765387a185a184a154715371849084a7817387a175a1a471a3716320
private theorem box27686_15_gram740_checked : box27686_15_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram738_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram740_run (by decide +kernel)

def box27686_15_gram738 : Tree 12 := .split 13 0x60728571817321737653637287a153713270817375a140717031 1 10 (56386349537030) box27686_15_gram739 box27686_15_gram740
private theorem box27686_15_gram738_checked : box27686_15_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram736_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram738_run box27686_15_gram738_left_eq box27686_15_gram738_right_eq box27686_15_gram739_checked box27686_15_gram740_checked

def box27686_15_gram736 : Tree 12 := .split 5 0x97839830807387a17031 1 7 (-33254500174424) box27686_15_gram737 box27686_15_gram738
private theorem box27686_15_gram736_checked : box27686_15_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram730_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram736_run box27686_15_gram736_left_eq box27686_15_gram736_right_eq box27686_15_gram737_checked box27686_15_gram738_checked

def box27686_15_gram730 : Tree 12 := .split 0 0x0 3 7 (75275052380290) box27686_15_gram731 box27686_15_gram736
private theorem box27686_15_gram730_checked : box27686_15_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram722_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram730_run box27686_15_gram730_left_eq box27686_15_gram730_right_eq box27686_15_gram731_checked box27686_15_gram736_checked

def box27686_15_gram722 : Tree 12 := .split 0 0x0 1 10 (44820424855727) box27686_15_gram723 box27686_15_gram730
private theorem box27686_15_gram722_checked : box27686_15_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram720_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram722_run box27686_15_gram722_left_eq box27686_15_gram722_right_eq box27686_15_gram723_checked box27686_15_gram730_checked

def box27686_15_gram720 : Tree 12 := .split 2 0x98308073 1 7 (-44820424855727) box27686_15_gram721 box27686_15_gram722
theorem box27686_15_gram720_checked : box27686_15_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram719_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram720_run box27686_15_gram720_left_eq box27686_15_gram720_right_eq box27686_15_gram721_checked box27686_15_gram722_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
