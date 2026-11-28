module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box07.Bounds

/-! # Gram checks for row 27773 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_7_gram6_run : box27773_7_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_7_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_7_gram2_right

private def box27773_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram2_right 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box27773_7_gram6_left : Option (Grid 12) := box27773_7_gram6_leftRows.map Grid.ofRows
private theorem box27773_7_gram6_left_eq : splitChild? row27773Orientation.signs box27773_7_gram2_right 0 0 1 2 (53924485936099) false = box27773_7_gram6_left := by decide +kernel

private def box27773_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram2_right 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box27773_7_gram6_right : Option (Grid 12) := box27773_7_gram6_rightRows.map Grid.ofRows
private theorem box27773_7_gram6_right_eq : splitChild? row27773Orientation.signs box27773_7_gram2_right 0 0 1 2 (53924485936099) true = box27773_7_gram6_right := by decide +kernel

private def box27773_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram6_left.bind (run row27773Orientation.signs 3 0xa28150215210))).map Grid.toRows)
private def box27773_7_gram7_run0 : Option (Grid 12) := box27773_7_gram7_run0Rows.map Grid.ofRows
private theorem box27773_7_gram7_run0_eq : (box27773_7_gram6_left.bind (run row27773Orientation.signs 3 0xa28150215210)) = box27773_7_gram7_run0 := by decide +kernel

private theorem box27773_7_gram7_run : box27773_7_gram6_left.bind (run row27773Orientation.signs 3 0xa28150215210) = box27773_7_gram7_run0 :=
  box27773_7_gram7_run0_eq

private def box27773_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram7_run0 0 0 0 5 (94536419763198) false).map Grid.toRows)
private def box27773_7_gram7_left : Option (Grid 12) := box27773_7_gram7_leftRows.map Grid.ofRows
private theorem box27773_7_gram7_left_eq : splitChild? row27773Orientation.signs box27773_7_gram7_run0 0 0 0 5 (94536419763198) false = box27773_7_gram7_left := by decide +kernel

private def box27773_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram7_run0 0 0 0 5 (94536419763198) true).map Grid.toRows)
private def box27773_7_gram7_right : Option (Grid 12) := box27773_7_gram7_rightRows.map Grid.ofRows
private theorem box27773_7_gram7_right_eq : splitChild? row27773Orientation.signs box27773_7_gram7_run0 0 0 0 5 (94536419763198) true = box27773_7_gram7_right := by decide +kernel

private def box27773_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram7_left.bind (run row27773Orientation.signs 32 0x40b9b4868476b8a586a584a5b065a674b564b593b49390536072b362605286327632853282a1a781a28182719540a475a465a2657364b2647154705486539053647263726352764275324351425140518521752173215321502143503250215095405210))).map Grid.toRows)
private def box27773_7_gram8_run0 : Option (Grid 12) := box27773_7_gram8_run0Rows.map Grid.ofRows
private theorem box27773_7_gram8_run0_eq : (box27773_7_gram7_left.bind (run row27773Orientation.signs 32 0x40b9b4868476b8a586a584a5b065a674b564b593b49390536072b362605286327632853282a1a781a28182719540a475a465a2657364b2647154705486539053647263726352764275324351425140518521752173215321502143503250215095405210)) = box27773_7_gram8_run0 := by decide +kernel

private def box27773_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram8_run0.bind (run row27773Orientation.signs 18 0x40b9b4868476b8a586a584a5b065a674b564b593b49390536072b3626052863276328532))).map Grid.toRows)
private def box27773_7_gram8_run32 : Option (Grid 12) := box27773_7_gram8_run32Rows.map Grid.ofRows
private theorem box27773_7_gram8_run32_eq : (box27773_7_gram8_run0.bind (run row27773Orientation.signs 18 0x40b9b4868476b8a586a584a5b065a674b564b593b49390536072b3626052863276328532)) = box27773_7_gram8_run32 := by decide +kernel

private theorem box27773_7_gram8_run : box27773_7_gram7_left.bind (run row27773Orientation.signs 50 0x40b9b4868476b8a586a584a5b065a674b564b593b49390536072b362605286327632853282a1a781a28182719540a475a465a2657364b2647154705486539053647263726352764275324351425140518521752173215321502143503250215095405210) = box27773_7_gram8_run32 :=
  run_from_eq row27773Orientation.signs 32 18 0x40b9b4868476b8a586a584a5b065a674b564b593b49390536072b362605286327632853282a1a781a28182719540a475a465a2657364b2647154705486539053647263726352764275324351425140518521752173215321502143503250215095405210 box27773_7_gram8_run0_eq (box27773_7_gram8_run32_eq)

def box27773_7_gram8 : Tree 12 := .close 50 0x40b9b4868476b8a586a584a5b065a674b564b593b49390536072b362605286327632853282a1a781a28182719540a475a465a2657364b2647154705486539053647263726352764275324351425140518521752173215321502143503250215095405210
private theorem box27773_7_gram8_checked : box27773_7_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram8_run (by decide +kernel)

private def box27773_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram7_right.bind (run row27773Orientation.signs 3 0xa06560524051))).map Grid.toRows)
private def box27773_7_gram9_run0 : Option (Grid 12) := box27773_7_gram9_run0Rows.map Grid.ofRows
private theorem box27773_7_gram9_run0_eq : (box27773_7_gram7_right.bind (run row27773Orientation.signs 3 0xa06560524051)) = box27773_7_gram9_run0 := by decide +kernel

private theorem box27773_7_gram9_run : box27773_7_gram7_right.bind (run row27773Orientation.signs 3 0xa06560524051) = box27773_7_gram9_run0 :=
  box27773_7_gram9_run0_eq

private def box27773_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram9_run0 0 0 1 2 (37535543704439) false).map Grid.toRows)
private def box27773_7_gram9_left : Option (Grid 12) := box27773_7_gram9_leftRows.map Grid.ofRows
private theorem box27773_7_gram9_left_eq : splitChild? row27773Orientation.signs box27773_7_gram9_run0 0 0 1 2 (37535543704439) false = box27773_7_gram9_left := by decide +kernel

private def box27773_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram9_run0 0 0 1 2 (37535543704439) true).map Grid.toRows)
private def box27773_7_gram9_right : Option (Grid 12) := box27773_7_gram9_rightRows.map Grid.ofRows
private theorem box27773_7_gram9_right_eq : splitChild? row27773Orientation.signs box27773_7_gram9_run0 0 0 1 2 (37535543704439) true = box27773_7_gram9_right := by decide +kernel

private def box27773_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_7_gram10_run0 : Option (Grid 12) := box27773_7_gram10_run0Rows.map Grid.ofRows
private theorem box27773_7_gram10_run0_eq : (box27773_7_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_7_gram10_run0 := by decide +kernel

private theorem box27773_7_gram10_run : box27773_7_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_7_gram10_run0 :=
  box27773_7_gram10_run0_eq

def box27773_7_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27773_7_gram10_checked : box27773_7_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram10_run (by decide +kernel)

private def box27773_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram9_right.bind (run row27773Orientation.signs 32 0x60a58132a2818271a021a450a6408132a2818271a021a4508132a281827181328271a0219053813282718132a28182719540a065905381328271a421a6409540b264905364728132a281827142515321a0213210))).map Grid.toRows)
private def box27773_7_gram11_run0 : Option (Grid 12) := box27773_7_gram11_run0Rows.map Grid.ofRows
private theorem box27773_7_gram11_run0_eq : (box27773_7_gram9_right.bind (run row27773Orientation.signs 32 0x60a58132a2818271a021a450a6408132a2818271a021a4508132a281827181328271a0219053813282718132a28182719540a065905381328271a421a6409540b264905364728132a281827142515321a0213210)) = box27773_7_gram11_run0 := by decide +kernel

private def box27773_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram11_run0.bind (run row27773Orientation.signs 10 0x60a58132a2818271a021a450a6408132a2818271))).map Grid.toRows)
private def box27773_7_gram11_run32 : Option (Grid 12) := box27773_7_gram11_run32Rows.map Grid.ofRows
private theorem box27773_7_gram11_run32_eq : (box27773_7_gram11_run0.bind (run row27773Orientation.signs 10 0x60a58132a2818271a021a450a6408132a2818271)) = box27773_7_gram11_run32 := by decide +kernel

private theorem box27773_7_gram11_run : box27773_7_gram9_right.bind (run row27773Orientation.signs 42 0x60a58132a2818271a021a450a6408132a2818271a021a4508132a281827181328271a0219053813282718132a28182719540a065905381328271a421a6409540b264905364728132a281827142515321a0213210) = box27773_7_gram11_run32 :=
  run_from_eq row27773Orientation.signs 32 10 0x60a58132a2818271a021a450a6408132a2818271a021a4508132a281827181328271a0219053813282718132a28182719540a065905381328271a421a6409540b264905364728132a281827142515321a0213210 box27773_7_gram11_run0_eq (box27773_7_gram11_run32_eq)

private def box27773_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram11_run32 0 0 0 5 (105338106321096) false).map Grid.toRows)
private def box27773_7_gram11_left : Option (Grid 12) := box27773_7_gram11_leftRows.map Grid.ofRows
private theorem box27773_7_gram11_left_eq : splitChild? row27773Orientation.signs box27773_7_gram11_run32 0 0 0 5 (105338106321096) false = box27773_7_gram11_left := by decide +kernel

private def box27773_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram11_run32 0 0 0 5 (105338106321096) true).map Grid.toRows)
private def box27773_7_gram11_right : Option (Grid 12) := box27773_7_gram11_rightRows.map Grid.ofRows
private theorem box27773_7_gram11_right_eq : splitChild? row27773Orientation.signs box27773_7_gram11_run32 0 0 0 5 (105338106321096) true = box27773_7_gram11_right := by decide +kernel

private def box27773_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram11_left.bind (run row27773Orientation.signs 32 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532813282a1a281827173217021b4906150a6409640954073a8a2b686a5a065b064715492539053b4926072b062a35285327532813282a1a2818271a721852175217321a0217021a450a6409540a2b6a065b2647154925390536472607260527042753281327032a281827142514051752173215321a021a4503250a64095405210))).map Grid.toRows)
private def box27773_7_gram12_run0 : Option (Grid 12) := box27773_7_gram12_run0Rows.map Grid.ofRows
private theorem box27773_7_gram12_run0_eq : (box27773_7_gram11_left.bind (run row27773Orientation.signs 32 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532813282a1a281827173217021b4906150a6409640954073a8a2b686a5a065b064715492539053b4926072b062a35285327532813282a1a2818271a721852175217321a0217021a450a6409540a2b6a065b2647154925390536472607260527042753281327032a281827142514051752173215321a021a4503250a64095405210)) = box27773_7_gram12_run0 := by decide +kernel

private def box27773_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram12_run0.bind (run row27773Orientation.signs 32 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532813282a1a281827173217021b4906150a6409640954073a8a2b686a5a065b064715492539053b4926072b062a35285327532813282a1a2818271a72185217521))).map Grid.toRows)
private def box27773_7_gram12_run32 : Option (Grid 12) := box27773_7_gram12_run32Rows.map Grid.ofRows
private theorem box27773_7_gram12_run32_eq : (box27773_7_gram12_run0.bind (run row27773Orientation.signs 32 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532813282a1a281827173217021b4906150a6409640954073a8a2b686a5a065b064715492539053b4926072b062a35285327532813282a1a2818271a72185217521)) = box27773_7_gram12_run32 := by decide +kernel

private def box27773_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram12_run32.bind (run row27773Orientation.signs 19 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532))).map Grid.toRows)
private def box27773_7_gram12_run64 : Option (Grid 12) := box27773_7_gram12_run64Rows.map Grid.ofRows
private theorem box27773_7_gram12_run64_eq : (box27773_7_gram12_run32.bind (run row27773Orientation.signs 19 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532)) = box27773_7_gram12_run64 := by decide +kernel

private theorem box27773_7_gram12_run : box27773_7_gram11_left.bind (run row27773Orientation.signs 83 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532813282a1a281827173217021b4906150a6409640954073a8a2b686a5a065b064715492539053b4926072b062a35285327532813282a1a2818271a721852175217321a0217021a450a6409540a2b6a065b2647154925390536472607260527042753281327032a281827142514051752173215321a021a4503250a64095405210) = box27773_7_gram12_run64 :=
  run_from_eq row27773Orientation.signs 32 51 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532813282a1a281827173217021b4906150a6409640954073a8a2b686a5a065b064715492539053b4926072b062a35285327532813282a1a2818271a721852175217321a0217021a450a6409540a2b6a065b2647154925390536472607260527042753281327032a281827142514051752173215321a021a4503250a64095405210 box27773_7_gram12_run0_eq (run_from_eq row27773Orientation.signs 32 19 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532813282a1a281827173217021b4906150a6409640954073a8a2b686a5a065b064715492539053b4926072b062a35285327532813282a1a2818271a72185217521 box27773_7_gram12_run32_eq (box27773_7_gram12_run64_eq))

def box27773_7_gram12 : Tree 12 := .close 83 0xa962a2818271a9b0964096baa6b9a9b660a5a165b06471549253905361826072a952a0527532813282a1a281827173217021b4906150a6409640954073a8a2b686a5a065b064715492539053b4926072b062a35285327532813282a1a2818271a721852175217321a0217021a450a6409540a2b6a065b2647154925390536472607260527042753281327032a281827142514051752173215321a021a4503250a64095405210
private theorem box27773_7_gram12_checked : box27773_7_gram12.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram12_run (by decide +kernel)

private def box27773_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram11_right.bind (run row27773Orientation.signs 4 0xa2b6a640a450a065))).map Grid.toRows)
private def box27773_7_gram13_run0 : Option (Grid 12) := box27773_7_gram13_run0Rows.map Grid.ofRows
private theorem box27773_7_gram13_run0_eq : (box27773_7_gram11_right.bind (run row27773Orientation.signs 4 0xa2b6a640a450a065)) = box27773_7_gram13_run0 := by decide +kernel

private theorem box27773_7_gram13_run : box27773_7_gram11_right.bind (run row27773Orientation.signs 4 0xa2b6a640a450a065) = box27773_7_gram13_run0 :=
  box27773_7_gram13_run0_eq

private def box27773_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram13_run0 0 0 1 2 (45730014820269) false).map Grid.toRows)
private def box27773_7_gram13_left : Option (Grid 12) := box27773_7_gram13_leftRows.map Grid.ofRows
private theorem box27773_7_gram13_left_eq : splitChild? row27773Orientation.signs box27773_7_gram13_run0 0 0 1 2 (45730014820269) false = box27773_7_gram13_left := by decide +kernel

private def box27773_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram13_run0 0 0 1 2 (45730014820269) true).map Grid.toRows)
private def box27773_7_gram13_right : Option (Grid 12) := box27773_7_gram13_rightRows.map Grid.ofRows
private theorem box27773_7_gram13_right_eq : splitChild? row27773Orientation.signs box27773_7_gram13_run0 0 0 1 2 (45730014820269) true = box27773_7_gram13_right := by decide +kernel

private def box27773_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram13_left.bind (run row27773Orientation.signs 27 0xa053a382a35282a1a2818271a321a2b6a065b26471546072a1527042753281327032a28182714251a621752173215321612052103210))).map Grid.toRows)
private def box27773_7_gram14_run0 : Option (Grid 12) := box27773_7_gram14_run0Rows.map Grid.ofRows
private theorem box27773_7_gram14_run0_eq : (box27773_7_gram13_left.bind (run row27773Orientation.signs 27 0xa053a382a35282a1a2818271a321a2b6a065b26471546072a1527042753281327032a28182714251a621752173215321612052103210)) = box27773_7_gram14_run0 := by decide +kernel

private theorem box27773_7_gram14_run : box27773_7_gram13_left.bind (run row27773Orientation.signs 27 0xa053a382a35282a1a2818271a321a2b6a065b26471546072a1527042753281327032a28182714251a621752173215321612052103210) = box27773_7_gram14_run0 :=
  box27773_7_gram14_run0_eq

def box27773_7_gram14 : Tree 12 := .close 27 0xa053a382a35282a1a2818271a321a2b6a065b26471546072a1527042753281327032a28182714251a621752173215321612052103210
private theorem box27773_7_gram14_checked : box27773_7_gram14.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram14_run (by decide +kernel)

private def box27773_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram13_right.bind (run row27773Orientation.signs 18 0xa562a652a2818271a62182a5a2657154a152615285327532813282717321532152103210))).map Grid.toRows)
private def box27773_7_gram15_run0 : Option (Grid 12) := box27773_7_gram15_run0Rows.map Grid.ofRows
private theorem box27773_7_gram15_run0_eq : (box27773_7_gram13_right.bind (run row27773Orientation.signs 18 0xa562a652a2818271a62182a5a2657154a152615285327532813282717321532152103210)) = box27773_7_gram15_run0 := by decide +kernel

private theorem box27773_7_gram15_run : box27773_7_gram13_right.bind (run row27773Orientation.signs 18 0xa562a652a2818271a62182a5a2657154a152615285327532813282717321532152103210) = box27773_7_gram15_run0 :=
  box27773_7_gram15_run0_eq

def box27773_7_gram15 : Tree 12 := .close 18 0xa562a652a2818271a62182a5a2657154a152615285327532813282717321532152103210
private theorem box27773_7_gram15_checked : box27773_7_gram15.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram15_run (by decide +kernel)

def box27773_7_gram13 : Tree 12 := .split 4 0xa2b6a640a450a065 1 2 (45730014820269) box27773_7_gram14 box27773_7_gram15
private theorem box27773_7_gram13_checked : box27773_7_gram13.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram13_run box27773_7_gram13_left_eq box27773_7_gram13_right_eq box27773_7_gram14_checked box27773_7_gram15_checked

def box27773_7_gram11 : Tree 12 := .split 42 0x60a58132a2818271a021a450a6408132a2818271a021a4508132a281827181328271a0219053813282718132a28182719540a065905381328271a421a6409540b264905364728132a281827142515321a0213210 0 5 (105338106321096) box27773_7_gram12 box27773_7_gram13
private theorem box27773_7_gram11_checked : box27773_7_gram11.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram11_run box27773_7_gram11_left_eq box27773_7_gram11_right_eq box27773_7_gram12_checked box27773_7_gram13_checked

def box27773_7_gram9 : Tree 12 := .split 3 0xa06560524051 1 2 (37535543704439) box27773_7_gram10 box27773_7_gram11
private theorem box27773_7_gram9_checked : box27773_7_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram9_run box27773_7_gram9_left_eq box27773_7_gram9_right_eq box27773_7_gram10_checked box27773_7_gram11_checked

def box27773_7_gram7 : Tree 12 := .split 3 0xa28150215210 0 5 (94536419763198) box27773_7_gram8 box27773_7_gram9
private theorem box27773_7_gram7_checked : box27773_7_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram7_run box27773_7_gram7_left_eq box27773_7_gram7_right_eq box27773_7_gram8_checked box27773_7_gram9_checked

private theorem box27773_7_gram16_run : box27773_7_gram6_right.bind (run row27773Orientation.signs 0 0x0) = box27773_7_gram6_right :=
  run_from_zero row27773Orientation.signs 0 box27773_7_gram6_right

private def box27773_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram6_right 0 0 0 5 (93488898500248) false).map Grid.toRows)
private def box27773_7_gram16_left : Option (Grid 12) := box27773_7_gram16_leftRows.map Grid.ofRows
private theorem box27773_7_gram16_left_eq : splitChild? row27773Orientation.signs box27773_7_gram6_right 0 0 0 5 (93488898500248) false = box27773_7_gram16_left := by decide +kernel

private def box27773_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram6_right 0 0 0 5 (93488898500248) true).map Grid.toRows)
private def box27773_7_gram16_right : Option (Grid 12) := box27773_7_gram16_rightRows.map Grid.ofRows
private theorem box27773_7_gram16_right_eq : splitChild? row27773Orientation.signs box27773_7_gram6_right 0 0 0 5 (93488898500248) true = box27773_7_gram16_right := by decide +kernel

private def box27773_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram16_left.bind (run row27773Orientation.signs 5 0x76427032405132505210))).map Grid.toRows)
private def box27773_7_gram17_run0 : Option (Grid 12) := box27773_7_gram17_run0Rows.map Grid.ofRows
private theorem box27773_7_gram17_run0_eq : (box27773_7_gram16_left.bind (run row27773Orientation.signs 5 0x76427032405132505210)) = box27773_7_gram17_run0 := by decide +kernel

private theorem box27773_7_gram17_run : box27773_7_gram16_left.bind (run row27773Orientation.signs 5 0x76427032405132505210) = box27773_7_gram17_run0 :=
  box27773_7_gram17_run0_eq

private def box27773_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram17_run0 0 0 1 2 (70313428167759) false).map Grid.toRows)
private def box27773_7_gram17_left : Option (Grid 12) := box27773_7_gram17_leftRows.map Grid.ofRows
private theorem box27773_7_gram17_left_eq : splitChild? row27773Orientation.signs box27773_7_gram17_run0 0 0 1 2 (70313428167759) false = box27773_7_gram17_left := by decide +kernel

private def box27773_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram17_run0 0 0 1 2 (70313428167759) true).map Grid.toRows)
private def box27773_7_gram17_right : Option (Grid 12) := box27773_7_gram17_rightRows.map Grid.ofRows
private theorem box27773_7_gram17_right_eq : splitChild? row27773Orientation.signs box27773_7_gram17_run0 0 0 1 2 (70313428167759) true = box27773_7_gram17_right := by decide +kernel

private def box27773_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram17_left.bind (run row27773Orientation.signs 32 0xb490a450a065b0649053b492b062a6409540a475a06592539053637260727321a02170219540a265b26471549053604275328032a27142517321532152103210))).map Grid.toRows)
private def box27773_7_gram18_run0 : Option (Grid 12) := box27773_7_gram18_run0Rows.map Grid.ofRows
private theorem box27773_7_gram18_run0_eq : (box27773_7_gram17_left.bind (run row27773Orientation.signs 32 0xb490a450a065b0649053b492b062a6409540a475a06592539053637260727321a02170219540a265b26471549053604275328032a27142517321532152103210)) = box27773_7_gram18_run0 := by decide +kernel

private theorem box27773_7_gram18_run : box27773_7_gram17_left.bind (run row27773Orientation.signs 32 0xb490a450a065b0649053b492b062a6409540a475a06592539053637260727321a02170219540a265b26471549053604275328032a27142517321532152103210) = box27773_7_gram18_run0 :=
  box27773_7_gram18_run0_eq

private def box27773_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram18_run0 0 0 0 5 (82163451310875) false).map Grid.toRows)
private def box27773_7_gram18_left : Option (Grid 12) := box27773_7_gram18_leftRows.map Grid.ofRows
private theorem box27773_7_gram18_left_eq : splitChild? row27773Orientation.signs box27773_7_gram18_run0 0 0 0 5 (82163451310875) false = box27773_7_gram18_left := by decide +kernel

private def box27773_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram18_run0 0 0 0 5 (82163451310875) true).map Grid.toRows)
private def box27773_7_gram18_right : Option (Grid 12) := box27773_7_gram18_rightRows.map Grid.ofRows
private theorem box27773_7_gram18_right_eq : splitChild? row27773Orientation.signs box27773_7_gram18_run0 0 0 0 5 (82163451310875) true = box27773_7_gram18_right := by decide +kernel

private def box27773_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram18_left.bind (run row27773Orientation.signs 32 0xb0a4b064a0836072a352b052b490a450a2b6b2a5a065b0647054b593a08390536472b362a352635260528032a27140514231a32143503250a640954075205210))).map Grid.toRows)
private def box27773_7_gram19_run0 : Option (Grid 12) := box27773_7_gram19_run0Rows.map Grid.ofRows
private theorem box27773_7_gram19_run0_eq : (box27773_7_gram18_left.bind (run row27773Orientation.signs 32 0xb0a4b064a0836072a352b052b490a450a2b6b2a5a065b0647054b593a08390536472b362a352635260528032a27140514231a32143503250a640954075205210)) = box27773_7_gram19_run0 := by decide +kernel

private theorem box27773_7_gram19_run : box27773_7_gram18_left.bind (run row27773Orientation.signs 32 0xb0a4b064a0836072a352b052b490a450a2b6b2a5a065b0647054b593a08390536472b362a352635260528032a27140514231a32143503250a640954075205210) = box27773_7_gram19_run0 :=
  box27773_7_gram19_run0_eq

def box27773_7_gram19 : Tree 12 := .close 32 0xb0a4b064a0836072a352b052b490a450a2b6b2a5a065b0647054b593a08390536472b362a352635260528032a27140514231a32143503250a640954075205210
private theorem box27773_7_gram19_checked : box27773_7_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram19_run (by decide +kernel)

private def box27773_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram18_right.bind (run row27773Orientation.signs 32 0xba74b764a754647276327532b7a1a78142515321a4b0b490a450b14063b952b6b276b2a5b365a06596b4b764b064b593b193a0839053b043a3218021b49096509540b340a2b6b06491549053637260727632a271827173217021b4904350a6409540b264b064715490536472b0626352605275324051423143509150))).map Grid.toRows)
private def box27773_7_gram20_run0 : Option (Grid 12) := box27773_7_gram20_run0Rows.map Grid.ofRows
private theorem box27773_7_gram20_run0_eq : (box27773_7_gram18_right.bind (run row27773Orientation.signs 32 0xba74b764a754647276327532b7a1a78142515321a4b0b490a450b14063b952b6b276b2a5b365a06596b4b764b064b593b193a0839053b043a3218021b49096509540b340a2b6b06491549053637260727632a271827173217021b4904350a6409540b264b064715490536472b0626352605275324051423143509150)) = box27773_7_gram20_run0 := by decide +kernel

private def box27773_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram20_run0.bind (run row27773Orientation.signs 30 0xba74b764a754647276327532b7a1a78142515321a4b0b490a450b14063b952b6b276b2a5b365a06596b4b764b064b593b193a0839053b043a3218021))).map Grid.toRows)
private def box27773_7_gram20_run32 : Option (Grid 12) := box27773_7_gram20_run32Rows.map Grid.ofRows
private theorem box27773_7_gram20_run32_eq : (box27773_7_gram20_run0.bind (run row27773Orientation.signs 30 0xba74b764a754647276327532b7a1a78142515321a4b0b490a450b14063b952b6b276b2a5b365a06596b4b764b064b593b193a0839053b043a3218021)) = box27773_7_gram20_run32 := by decide +kernel

private theorem box27773_7_gram20_run : box27773_7_gram18_right.bind (run row27773Orientation.signs 62 0xba74b764a754647276327532b7a1a78142515321a4b0b490a450b14063b952b6b276b2a5b365a06596b4b764b064b593b193a0839053b043a3218021b49096509540b340a2b6b06491549053637260727632a271827173217021b4904350a6409540b264b064715490536472b0626352605275324051423143509150) = box27773_7_gram20_run32 :=
  run_from_eq row27773Orientation.signs 32 30 0xba74b764a754647276327532b7a1a78142515321a4b0b490a450b14063b952b6b276b2a5b365a06596b4b764b064b593b193a0839053b043a3218021b49096509540b340a2b6b06491549053637260727632a271827173217021b4904350a6409540b264b064715490536472b0626352605275324051423143509150 box27773_7_gram20_run0_eq (box27773_7_gram20_run32_eq)

def box27773_7_gram20 : Tree 12 := .close 62 0xba74b764a754647276327532b7a1a78142515321a4b0b490a450b14063b952b6b276b2a5b365a06596b4b764b064b593b193a0839053b043a3218021b49096509540b340a2b6b06491549053637260727632a271827173217021b4904350a6409540b264b064715490536472b0626352605275324051423143509150
private theorem box27773_7_gram20_checked : box27773_7_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram20_run (by decide +kernel)

def box27773_7_gram18 : Tree 12 := .split 32 0xb490a450a065b0649053b492b062a6409540a475a06592539053637260727321a02170219540a265b26471549053604275328032a27142517321532152103210 0 5 (82163451310875) box27773_7_gram19 box27773_7_gram20
private theorem box27773_7_gram18_checked : box27773_7_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram18_run box27773_7_gram18_left_eq box27773_7_gram18_right_eq box27773_7_gram19_checked box27773_7_gram20_checked

private def box27773_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram17_right.bind (run row27773Orientation.signs 32 0xa083a621a321a265a065a621a485a2659053a671a271954084309053763285326132a7814350954085307154905363726352615275328032827142517321532152103210))).map Grid.toRows)
private def box27773_7_gram21_run0 : Option (Grid 12) := box27773_7_gram21_run0Rows.map Grid.ofRows
private theorem box27773_7_gram21_run0_eq : (box27773_7_gram17_right.bind (run row27773Orientation.signs 32 0xa083a621a321a265a065a621a485a2659053a671a271954084309053763285326132a7814350954085307154905363726352615275328032827142517321532152103210)) = box27773_7_gram21_run0 := by decide +kernel

private def box27773_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram21_run0.bind (run row27773Orientation.signs 2 0xa083a621))).map Grid.toRows)
private def box27773_7_gram21_run32 : Option (Grid 12) := box27773_7_gram21_run32Rows.map Grid.ofRows
private theorem box27773_7_gram21_run32_eq : (box27773_7_gram21_run0.bind (run row27773Orientation.signs 2 0xa083a621)) = box27773_7_gram21_run32 := by decide +kernel

private theorem box27773_7_gram21_run : box27773_7_gram17_right.bind (run row27773Orientation.signs 34 0xa083a621a321a265a065a621a485a2659053a671a271954084309053763285326132a7814350954085307154905363726352615275328032827142517321532152103210) = box27773_7_gram21_run32 :=
  run_from_eq row27773Orientation.signs 32 2 0xa083a621a321a265a065a621a485a2659053a671a271954084309053763285326132a7814350954085307154905363726352615275328032827142517321532152103210 box27773_7_gram21_run0_eq (box27773_7_gram21_run32_eq)

private def box27773_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram21_run32 0 0 0 5 (82163451310875) false).map Grid.toRows)
private def box27773_7_gram21_left : Option (Grid 12) := box27773_7_gram21_leftRows.map Grid.ofRows
private theorem box27773_7_gram21_left_eq : splitChild? row27773Orientation.signs box27773_7_gram21_run32 0 0 0 5 (82163451310875) false = box27773_7_gram21_left := by decide +kernel

private def box27773_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram21_run32 0 0 0 5 (82163451310875) true).map Grid.toRows)
private def box27773_7_gram21_right : Option (Grid 12) := box27773_7_gram21_rightRows.map Grid.ofRows
private theorem box27773_7_gram21_right_eq : splitChild? row27773Orientation.signs box27773_7_gram21_run32 0 0 0 5 (82163451310875) true = box27773_7_gram21_right := by decide +kernel

private def box27773_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram21_left.bind (run row27773Orientation.signs 32 0x9265526363a26392a362a271a32163909250a640954096baa6b9a9b660a596b47154a08392539053a3527532a271a321b490a950a6509650a450a640954073a860a5a265a065b064a0839053b4926072b062a352a781a2818271a721a3219250a640954060a5a265b26471547054a083925390536072a35270426042753240514231a4504350954053105210))).map Grid.toRows)
private def box27773_7_gram22_run0 : Option (Grid 12) := box27773_7_gram22_run0Rows.map Grid.ofRows
private theorem box27773_7_gram22_run0_eq : (box27773_7_gram21_left.bind (run row27773Orientation.signs 32 0x9265526363a26392a362a271a32163909250a640954096baa6b9a9b660a596b47154a08392539053a3527532a271a321b490a950a6509650a450a640954073a860a5a265a065b064a0839053b4926072b062a352a781a2818271a721a3219250a640954060a5a265b26471547054a083925390536072a35270426042753240514231a4504350954053105210)) = box27773_7_gram22_run0 := by decide +kernel

private def box27773_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram22_run0.bind (run row27773Orientation.signs 32 0x9265526363a26392a362a271a32163909250a640954096baa6b9a9b660a596b47154a08392539053a3527532a271a321b490a950a6509650a450a640954073a860a5a265a065b064a0839053))).map Grid.toRows)
private def box27773_7_gram22_run32 : Option (Grid 12) := box27773_7_gram22_run32Rows.map Grid.ofRows
private theorem box27773_7_gram22_run32_eq : (box27773_7_gram22_run0.bind (run row27773Orientation.signs 32 0x9265526363a26392a362a271a32163909250a640954096baa6b9a9b660a596b47154a08392539053a3527532a271a321b490a950a6509650a450a640954073a860a5a265a065b064a0839053)) = box27773_7_gram22_run32 := by decide +kernel

private def box27773_7_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram22_run32.bind (run row27773Orientation.signs 6 0x9265526363a26392a362a271))).map Grid.toRows)
private def box27773_7_gram22_run64 : Option (Grid 12) := box27773_7_gram22_run64Rows.map Grid.ofRows
private theorem box27773_7_gram22_run64_eq : (box27773_7_gram22_run32.bind (run row27773Orientation.signs 6 0x9265526363a26392a362a271)) = box27773_7_gram22_run64 := by decide +kernel

private theorem box27773_7_gram22_run : box27773_7_gram21_left.bind (run row27773Orientation.signs 70 0x9265526363a26392a362a271a32163909250a640954096baa6b9a9b660a596b47154a08392539053a3527532a271a321b490a950a6509650a450a640954073a860a5a265a065b064a0839053b4926072b062a352a781a2818271a721a3219250a640954060a5a265b26471547054a083925390536072a35270426042753240514231a4504350954053105210) = box27773_7_gram22_run64 :=
  run_from_eq row27773Orientation.signs 32 38 0x9265526363a26392a362a271a32163909250a640954096baa6b9a9b660a596b47154a08392539053a3527532a271a321b490a950a6509650a450a640954073a860a5a265a065b064a0839053b4926072b062a352a781a2818271a721a3219250a640954060a5a265b26471547054a083925390536072a35270426042753240514231a4504350954053105210 box27773_7_gram22_run0_eq (run_from_eq row27773Orientation.signs 32 6 0x9265526363a26392a362a271a32163909250a640954096baa6b9a9b660a596b47154a08392539053a3527532a271a321b490a950a6509650a450a640954073a860a5a265a065b064a0839053 box27773_7_gram22_run32_eq (box27773_7_gram22_run64_eq))

def box27773_7_gram22 : Tree 12 := .close 70 0x9265526363a26392a362a271a32163909250a640954096baa6b9a9b660a596b47154a08392539053a3527532a271a321b490a950a6509650a450a640954073a860a5a265a065b064a0839053b4926072b062a352a781a2818271a721a3219250a640954060a5a265b26471547054a083925390536072a35270426042753240514231a4504350954053105210
private theorem box27773_7_gram22_checked : box27773_7_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram22_run (by decide +kernel)

private def box27773_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram21_right.bind (run row27773Orientation.signs 21 0xa960a94096baa6b9a9b6a950a6509650a450a64096409540a065a0839053a35260524051a45053105210))).map Grid.toRows)
private def box27773_7_gram23_run0 : Option (Grid 12) := box27773_7_gram23_run0Rows.map Grid.ofRows
private theorem box27773_7_gram23_run0_eq : (box27773_7_gram21_right.bind (run row27773Orientation.signs 21 0xa960a94096baa6b9a9b6a950a6509650a450a64096409540a065a0839053a35260524051a45053105210)) = box27773_7_gram23_run0 := by decide +kernel

private theorem box27773_7_gram23_run : box27773_7_gram21_right.bind (run row27773Orientation.signs 21 0xa960a94096baa6b9a9b6a950a6509650a450a64096409540a065a0839053a35260524051a45053105210) = box27773_7_gram23_run0 :=
  box27773_7_gram23_run0_eq

def box27773_7_gram23 : Tree 12 := .close 21 0xa960a94096baa6b9a9b6a950a6509650a450a64096409540a065a0839053a35260524051a45053105210
private theorem box27773_7_gram23_checked : box27773_7_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram23_run (by decide +kernel)

def box27773_7_gram21 : Tree 12 := .split 34 0xa083a621a321a265a065a621a485a2659053a671a271954084309053763285326132a7814350954085307154905363726352615275328032827142517321532152103210 0 5 (82163451310875) box27773_7_gram22 box27773_7_gram23
private theorem box27773_7_gram21_checked : box27773_7_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram21_run box27773_7_gram21_left_eq box27773_7_gram21_right_eq box27773_7_gram22_checked box27773_7_gram23_checked

def box27773_7_gram17 : Tree 12 := .split 5 0x76427032405132505210 1 2 (70313428167759) box27773_7_gram18 box27773_7_gram21
private theorem box27773_7_gram17_checked : box27773_7_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram17_run box27773_7_gram17_left_eq box27773_7_gram17_right_eq box27773_7_gram18_checked box27773_7_gram21_checked

private def box27773_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram16_right.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_7_gram24_run0 : Option (Grid 12) := box27773_7_gram24_run0Rows.map Grid.ofRows
private theorem box27773_7_gram24_run0_eq : (box27773_7_gram16_right.bind (run row27773Orientation.signs 1 0x4051)) = box27773_7_gram24_run0 := by decide +kernel

private theorem box27773_7_gram24_run : box27773_7_gram16_right.bind (run row27773Orientation.signs 1 0x4051) = box27773_7_gram24_run0 :=
  box27773_7_gram24_run0_eq

private def box27773_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram24_run0 0 0 1 2 (70313428167759) false).map Grid.toRows)
private def box27773_7_gram24_left : Option (Grid 12) := box27773_7_gram24_leftRows.map Grid.ofRows
private theorem box27773_7_gram24_left_eq : splitChild? row27773Orientation.signs box27773_7_gram24_run0 0 0 1 2 (70313428167759) false = box27773_7_gram24_left := by decide +kernel

private def box27773_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram24_run0 0 0 1 2 (70313428167759) true).map Grid.toRows)
private def box27773_7_gram24_right : Option (Grid 12) := box27773_7_gram24_rightRows.map Grid.ofRows
private theorem box27773_7_gram24_right_eq : splitChild? row27773Orientation.signs box27773_7_gram24_run0 0 0 1 2 (70313428167759) true = box27773_7_gram24_right := by decide +kernel

private def box27773_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram24_left.bind (run row27773Orientation.signs 21 0xa265a640a083a321a265a640a083a321a2656072a421702180327032a281827142517321602152103210))).map Grid.toRows)
private def box27773_7_gram25_run0 : Option (Grid 12) := box27773_7_gram25_run0Rows.map Grid.ofRows
private theorem box27773_7_gram25_run0_eq : (box27773_7_gram24_left.bind (run row27773Orientation.signs 21 0xa265a640a083a321a265a640a083a321a2656072a421702180327032a281827142517321602152103210)) = box27773_7_gram25_run0 := by decide +kernel

private theorem box27773_7_gram25_run : box27773_7_gram24_left.bind (run row27773Orientation.signs 21 0xa265a640a083a321a265a640a083a321a2656072a421702180327032a281827142517321602152103210) = box27773_7_gram25_run0 :=
  box27773_7_gram25_run0_eq

private def box27773_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram25_run0 0 0 0 5 (104814345689621) false).map Grid.toRows)
private def box27773_7_gram25_left : Option (Grid 12) := box27773_7_gram25_leftRows.map Grid.ofRows
private theorem box27773_7_gram25_left_eq : splitChild? row27773Orientation.signs box27773_7_gram25_run0 0 0 0 5 (104814345689621) false = box27773_7_gram25_left := by decide +kernel

private def box27773_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram25_run0 0 0 0 5 (104814345689621) true).map Grid.toRows)
private def box27773_7_gram25_right : Option (Grid 12) := box27773_7_gram25_rightRows.map Grid.ofRows
private theorem box27773_7_gram25_right_eq : splitChild? row27773Orientation.signs box27773_7_gram25_run0 0 0 0 5 (104814345689621) true = box27773_7_gram25_right := by decide +kernel

private def box27773_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram25_left.bind (run row27773Orientation.signs 32 0x53a2a38282a1a281827171949754915497537543a15275329150954073a8a2659053a352a721a621a321732143509540a2657154905375324051a621615053105210))).map Grid.toRows)
private def box27773_7_gram26_run0 : Option (Grid 12) := box27773_7_gram26_run0Rows.map Grid.ofRows
private theorem box27773_7_gram26_run0_eq : (box27773_7_gram25_left.bind (run row27773Orientation.signs 32 0x53a2a38282a1a281827171949754915497537543a15275329150954073a8a2659053a352a721a621a321732143509540a2657154905375324051a621615053105210)) = box27773_7_gram26_run0 := by decide +kernel

private def box27773_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram26_run0.bind (run row27773Orientation.signs 1 0x53a2))).map Grid.toRows)
private def box27773_7_gram26_run32 : Option (Grid 12) := box27773_7_gram26_run32Rows.map Grid.ofRows
private theorem box27773_7_gram26_run32_eq : (box27773_7_gram26_run0.bind (run row27773Orientation.signs 1 0x53a2)) = box27773_7_gram26_run32 := by decide +kernel

private theorem box27773_7_gram26_run : box27773_7_gram25_left.bind (run row27773Orientation.signs 33 0x53a2a38282a1a281827171949754915497537543a15275329150954073a8a2659053a352a721a621a321732143509540a2657154905375324051a621615053105210) = box27773_7_gram26_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0x53a2a38282a1a281827171949754915497537543a15275329150954073a8a2659053a352a721a621a321732143509540a2657154905375324051a621615053105210 box27773_7_gram26_run0_eq (box27773_7_gram26_run32_eq)

def box27773_7_gram26 : Tree 12 := .close 33 0x53a2a38282a1a281827171949754915497537543a15275329150954073a8a2659053a352a721a621a321732143509540a2657154905375324051a621615053105210
private theorem box27773_7_gram26_checked : box27773_7_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram26_run (by decide +kernel)

private def box27773_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram25_right.bind (run row27773Orientation.signs 16 0x21747154427375437532713273a8a352a7214350a2654051a621615053105210))).map Grid.toRows)
private def box27773_7_gram27_run0 : Option (Grid 12) := box27773_7_gram27_run0Rows.map Grid.ofRows
private theorem box27773_7_gram27_run0_eq : (box27773_7_gram25_right.bind (run row27773Orientation.signs 16 0x21747154427375437532713273a8a352a7214350a2654051a621615053105210)) = box27773_7_gram27_run0 := by decide +kernel

private theorem box27773_7_gram27_run : box27773_7_gram25_right.bind (run row27773Orientation.signs 16 0x21747154427375437532713273a8a352a7214350a2654051a621615053105210) = box27773_7_gram27_run0 :=
  box27773_7_gram27_run0_eq

def box27773_7_gram27 : Tree 12 := .close 16 0x21747154427375437532713273a8a352a7214350a2654051a621615053105210
private theorem box27773_7_gram27_checked : box27773_7_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram27_run (by decide +kernel)

def box27773_7_gram25 : Tree 12 := .split 21 0xa265a640a083a321a265a640a083a321a2656072a421702180327032a281827142517321602152103210 0 5 (104814345689621) box27773_7_gram26 box27773_7_gram27
private theorem box27773_7_gram25_checked : box27773_7_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram25_run box27773_7_gram25_left_eq box27773_7_gram25_right_eq box27773_7_gram26_checked box27773_7_gram27_checked

private def box27773_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram24_right.bind (run row27773Orientation.signs 18 0x8132803282a1a28173a8813282a1a721a321a265a621a2656152a2814251823152103210))).map Grid.toRows)
private def box27773_7_gram28_run0 : Option (Grid 12) := box27773_7_gram28_run0Rows.map Grid.ofRows
private theorem box27773_7_gram28_run0_eq : (box27773_7_gram24_right.bind (run row27773Orientation.signs 18 0x8132803282a1a28173a8813282a1a721a321a265a621a2656152a2814251823152103210)) = box27773_7_gram28_run0 := by decide +kernel

private theorem box27773_7_gram28_run : box27773_7_gram24_right.bind (run row27773Orientation.signs 18 0x8132803282a1a28173a8813282a1a721a321a265a621a2656152a2814251823152103210) = box27773_7_gram28_run0 :=
  box27773_7_gram28_run0_eq

private def box27773_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram28_run0 0 0 0 5 (104814345689621) false).map Grid.toRows)
private def box27773_7_gram28_left : Option (Grid 12) := box27773_7_gram28_leftRows.map Grid.ofRows
private theorem box27773_7_gram28_left_eq : splitChild? row27773Orientation.signs box27773_7_gram28_run0 0 0 0 5 (104814345689621) false = box27773_7_gram28_left := by decide +kernel

private def box27773_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram28_run0 0 0 0 5 (104814345689621) true).map Grid.toRows)
private def box27773_7_gram28_right : Option (Grid 12) := box27773_7_gram28_rightRows.map Grid.ofRows
private theorem box27773_7_gram28_right_eq : splitChild? row27773Orientation.signs box27773_7_gram28_run0 0 0 0 5 (104814345689621) true = box27773_7_gram28_right := by decide +kernel

private def box27773_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram28_left.bind (run row27773Orientation.signs 32 0x734073a870a8a098a9b67094806498539753905370a273828472a35298428532753282a1a781a28182718461a721a6218621a321965064504350a1509640954073a886a560a5a265a0657154a08392539053a35261526052853275324051423143509540853053105210))).map Grid.toRows)
private def box27773_7_gram29_run0 : Option (Grid 12) := box27773_7_gram29_run0Rows.map Grid.ofRows
private theorem box27773_7_gram29_run0_eq : (box27773_7_gram28_left.bind (run row27773Orientation.signs 32 0x734073a870a8a098a9b67094806498539753905370a273828472a35298428532753282a1a781a28182718461a721a6218621a321965064504350a1509640954073a886a560a5a265a0657154a08392539053a35261526052853275324051423143509540853053105210)) = box27773_7_gram29_run0 := by decide +kernel

private def box27773_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram29_run0.bind (run row27773Orientation.signs 21 0x734073a870a8a098a9b67094806498539753905370a273828472a35298428532753282a1a781a2818271))).map Grid.toRows)
private def box27773_7_gram29_run32 : Option (Grid 12) := box27773_7_gram29_run32Rows.map Grid.ofRows
private theorem box27773_7_gram29_run32_eq : (box27773_7_gram29_run0.bind (run row27773Orientation.signs 21 0x734073a870a8a098a9b67094806498539753905370a273828472a35298428532753282a1a781a2818271)) = box27773_7_gram29_run32 := by decide +kernel

private theorem box27773_7_gram29_run : box27773_7_gram28_left.bind (run row27773Orientation.signs 53 0x734073a870a8a098a9b67094806498539753905370a273828472a35298428532753282a1a781a28182718461a721a6218621a321965064504350a1509640954073a886a560a5a265a0657154a08392539053a35261526052853275324051423143509540853053105210) = box27773_7_gram29_run32 :=
  run_from_eq row27773Orientation.signs 32 21 0x734073a870a8a098a9b67094806498539753905370a273828472a35298428532753282a1a781a28182718461a721a6218621a321965064504350a1509640954073a886a560a5a265a0657154a08392539053a35261526052853275324051423143509540853053105210 box27773_7_gram29_run0_eq (box27773_7_gram29_run32_eq)

def box27773_7_gram29 : Tree 12 := .close 53 0x734073a870a8a098a9b67094806498539753905370a273828472a35298428532753282a1a781a28182718461a721a6218621a321965064504350a1509640954073a886a560a5a265a0657154a08392539053a35261526052853275324051423143509540853053105210
private theorem box27773_7_gram29_checked : box27773_7_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram29_run (by decide +kernel)

private def box27773_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram28_right.bind (run row27773Orientation.signs 32 0xa96096baa6b9a098a9b69053803282a1a621a980965061509640954060a5a08398539053984285328132803282a18461a621a321954086a5a265a06592539053615260529540853053105210))).map Grid.toRows)
private def box27773_7_gram30_run0 : Option (Grid 12) := box27773_7_gram30_run0Rows.map Grid.ofRows
private theorem box27773_7_gram30_run0_eq : (box27773_7_gram28_right.bind (run row27773Orientation.signs 32 0xa96096baa6b9a098a9b69053803282a1a621a980965061509640954060a5a08398539053984285328132803282a18461a621a321954086a5a265a06592539053615260529540853053105210)) = box27773_7_gram30_run0 := by decide +kernel

private def box27773_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram30_run0.bind (run row27773Orientation.signs 6 0xa96096baa6b9a098a9b69053))).map Grid.toRows)
private def box27773_7_gram30_run32 : Option (Grid 12) := box27773_7_gram30_run32Rows.map Grid.ofRows
private theorem box27773_7_gram30_run32_eq : (box27773_7_gram30_run0.bind (run row27773Orientation.signs 6 0xa96096baa6b9a098a9b69053)) = box27773_7_gram30_run32 := by decide +kernel

private theorem box27773_7_gram30_run : box27773_7_gram28_right.bind (run row27773Orientation.signs 38 0xa96096baa6b9a098a9b69053803282a1a621a980965061509640954060a5a08398539053984285328132803282a18461a621a321954086a5a265a06592539053615260529540853053105210) = box27773_7_gram30_run32 :=
  run_from_eq row27773Orientation.signs 32 6 0xa96096baa6b9a098a9b69053803282a1a621a980965061509640954060a5a08398539053984285328132803282a18461a621a321954086a5a265a06592539053615260529540853053105210 box27773_7_gram30_run0_eq (box27773_7_gram30_run32_eq)

def box27773_7_gram30 : Tree 12 := .close 38 0xa96096baa6b9a098a9b69053803282a1a621a980965061509640954060a5a08398539053984285328132803282a18461a621a321954086a5a265a06592539053615260529540853053105210
private theorem box27773_7_gram30_checked : box27773_7_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram30_run (by decide +kernel)

def box27773_7_gram28 : Tree 12 := .split 18 0x8132803282a1a28173a8813282a1a721a321a265a621a2656152a2814251823152103210 0 5 (104814345689621) box27773_7_gram29 box27773_7_gram30
private theorem box27773_7_gram28_checked : box27773_7_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram28_run box27773_7_gram28_left_eq box27773_7_gram28_right_eq box27773_7_gram29_checked box27773_7_gram30_checked

def box27773_7_gram24 : Tree 12 := .split 1 0x4051 1 2 (70313428167759) box27773_7_gram25 box27773_7_gram28
private theorem box27773_7_gram24_checked : box27773_7_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram24_run box27773_7_gram24_left_eq box27773_7_gram24_right_eq box27773_7_gram25_checked box27773_7_gram28_checked

def box27773_7_gram16 : Tree 12 := .split 0 0x0 0 5 (93488898500248) box27773_7_gram17 box27773_7_gram24
private theorem box27773_7_gram16_checked : box27773_7_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram16_run box27773_7_gram16_left_eq box27773_7_gram16_right_eq box27773_7_gram17_checked box27773_7_gram24_checked

def box27773_7_gram6 : Tree 12 := .split 0 0x0 1 2 (53924485936099) box27773_7_gram7 box27773_7_gram16
theorem box27773_7_gram6_checked : box27773_7_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram6_run box27773_7_gram6_left_eq box27773_7_gram6_right_eq box27773_7_gram7_checked box27773_7_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
