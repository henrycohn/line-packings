module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.Bounds

/-! # Gram checks for row 22839 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram16_right.bind (run row22839Orientation.signs 3 0x4375a154a541))).map Grid.toRows)
private def box22839_0_gram36_run0 : Option (Grid 12) := box22839_0_gram36_run0Rows.map Grid.ofRows
private theorem box22839_0_gram36_run0_eq : (box22839_0_gram16_right.bind (run row22839Orientation.signs 3 0x4375a154a541)) = box22839_0_gram36_run0 := by decide +kernel

private theorem box22839_0_gram36_run : box22839_0_gram16_right.bind (run row22839Orientation.signs 3 0x4375a154a541) = box22839_0_gram36_run0 :=
  box22839_0_gram36_run0_eq

private def box22839_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram36_run0 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box22839_0_gram36_left : Option (Grid 12) := box22839_0_gram36_leftRows.map Grid.ofRows
private theorem box22839_0_gram36_left_eq : splitChild? row22839Orientation.signs box22839_0_gram36_run0 0 0 0 5 (160921300411226) false = box22839_0_gram36_left := by decide +kernel

private def box22839_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram36_run0 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box22839_0_gram36_right : Option (Grid 12) := box22839_0_gram36_rightRows.map Grid.ofRows
private theorem box22839_0_gram36_right_eq : splitChild? row22839Orientation.signs box22839_0_gram36_run0 0 0 0 5 (160921300411226) true = box22839_0_gram36_right := by decide +kernel

private def box22839_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram36_left.bind (run row22839Orientation.signs 32 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a25392534253805391439532853254328271a0514051a5419231432150216490439021509540a24021305420532053103210a398a198a287a095a1549853a753425391436052953282717351405192314321502121509540654021305420531032109253425391436052a0514051a5414321502164904390215095406540213054205320321042518051405150212150))).map Grid.toRows)
private def box22839_0_gram37_run0 : Option (Grid 12) := box22839_0_gram37_run0Rows.map Grid.ofRows
private theorem box22839_0_gram37_run0_eq : (box22839_0_gram36_left.bind (run row22839Orientation.signs 32 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a25392534253805391439532853254328271a0514051a5419231432150216490439021509540a24021305420532053103210a398a198a287a095a1549853a753425391436052953282717351405192314321502121509540654021305420531032109253425391436052a0514051a5414321502164904390215095406540213054205320321042518051405150212150)) = box22839_0_gram37_run0 := by decide +kernel

private def box22839_0_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram37_run0.bind (run row22839Orientation.signs 32 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a25392534253805391439532853254328271a0514051a5419231432150216490439021509540a24021305420532053103210a398a198a287a095a1549853a75342539143605295328271735140519231))).map Grid.toRows)
private def box22839_0_gram37_run32 : Option (Grid 12) := box22839_0_gram37_run32Rows.map Grid.ofRows
private theorem box22839_0_gram37_run32_eq : (box22839_0_gram37_run0.bind (run row22839Orientation.signs 32 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a25392534253805391439532853254328271a0514051a5419231432150216490439021509540a24021305420532053103210a398a198a287a095a1549853a75342539143605295328271735140519231)) = box22839_0_gram37_run32 := by decide +kernel

private def box22839_0_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram37_run32.bind (run row22839Orientation.signs 32 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a2539253425380539143953285325432))).map Grid.toRows)
private def box22839_0_gram37_run64 : Option (Grid 12) := box22839_0_gram37_run64Rows.map Grid.ofRows
private theorem box22839_0_gram37_run64_eq : (box22839_0_gram37_run32.bind (run row22839Orientation.signs 32 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a2539253425380539143953285325432)) = box22839_0_gram37_run64 := by decide +kernel

private def box22839_0_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram37_run64.bind (run row22839Orientation.signs 1 0x60b5))).map Grid.toRows)
private def box22839_0_gram37_run96 : Option (Grid 12) := box22839_0_gram37_run96Rows.map Grid.ofRows
private theorem box22839_0_gram37_run96_eq : (box22839_0_gram37_run64.bind (run row22839Orientation.signs 1 0x60b5)) = box22839_0_gram37_run96 := by decide +kernel

private theorem box22839_0_gram37_run : box22839_0_gram36_left.bind (run row22839Orientation.signs 97 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a25392534253805391439532853254328271a0514051a5419231432150216490439021509540a24021305420532053103210a398a198a287a095a1549853a753425391436052953282717351405192314321502121509540654021305420531032109253425391436052a0514051a5414321502164904390215095406540213054205320321042518051405150212150) = box22839_0_gram37_run96 :=
  run_from_eq row22839Orientation.signs 32 65 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a25392534253805391439532853254328271a0514051a5419231432150216490439021509540a24021305420532053103210a398a198a287a095a1549853a753425391436052953282717351405192314321502121509540654021305420531032109253425391436052a0514051a5414321502164904390215095406540213054205320321042518051405150212150 box22839_0_gram37_run0_eq (run_from_eq row22839Orientation.signs 32 33 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a25392534253805391439532853254328271a0514051a5419231432150216490439021509540a24021305420532053103210a398a198a287a095a1549853a75342539143605295328271735140519231 box22839_0_gram37_run32_eq (run_from_eq row22839Orientation.signs 32 1 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a2539253425380539143953285325432 box22839_0_gram37_run64_eq (box22839_0_gram37_run96_eq)))

def box22839_0_gram37 : Tree 12 := .close 97 0x60b5b0a4a0546593b4626352b05295325432b2a1954065406340a2402130532053103210a198a098b296b1a5a154a0549853a25392534253805391439532853254328271a0514051a5419231432150216490439021509540a24021305420532053103210a398a198a287a095a1549853a753425391436052953282717351405192314321502121509540654021305420531032109253425391436052a0514051a5414321502164904390215095406540213054205320321042518051405150212150
private theorem box22839_0_gram37_checked : box22839_0_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram37_run (by decide +kernel)

private def box22839_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram36_right.bind (run row22839Orientation.signs 4 0x4390425395305310))).map Grid.toRows)
private def box22839_0_gram38_run0 : Option (Grid 12) := box22839_0_gram38_run0Rows.map Grid.ofRows
private theorem box22839_0_gram38_run0_eq : (box22839_0_gram36_right.bind (run row22839Orientation.signs 4 0x4390425395305310)) = box22839_0_gram38_run0 := by decide +kernel

private theorem box22839_0_gram38_run : box22839_0_gram36_right.bind (run row22839Orientation.signs 4 0x4390425395305310) = box22839_0_gram38_run0 :=
  box22839_0_gram38_run0_eq

private def box22839_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram38_run0 0 0 4 5 (180948164742201) false).map Grid.toRows)
private def box22839_0_gram38_left : Option (Grid 12) := box22839_0_gram38_leftRows.map Grid.ofRows
private theorem box22839_0_gram38_left_eq : splitChild? row22839Orientation.signs box22839_0_gram38_run0 0 0 4 5 (180948164742201) false = box22839_0_gram38_left := by decide +kernel

private def box22839_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram38_run0 0 0 4 5 (180948164742201) true).map Grid.toRows)
private def box22839_0_gram38_right : Option (Grid 12) := box22839_0_gram38_rightRows.map Grid.ofRows
private theorem box22839_0_gram38_right_eq : splitChild? row22839Orientation.signs box22839_0_gram38_run0 0 0 4 5 (180948164742201) true = box22839_0_gram38_right := by decide +kernel

private def box22839_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram38_left.bind (run row22839Orientation.signs 12 0x954164906042a54143903240a15442539143435140514321))).map Grid.toRows)
private def box22839_0_gram39_run0 : Option (Grid 12) := box22839_0_gram39_run0Rows.map Grid.ofRows
private theorem box22839_0_gram39_run0_eq : (box22839_0_gram38_left.bind (run row22839Orientation.signs 12 0x954164906042a54143903240a15442539143435140514321)) = box22839_0_gram39_run0 := by decide +kernel

private theorem box22839_0_gram39_run : box22839_0_gram38_left.bind (run row22839Orientation.signs 12 0x954164906042a54143903240a15442539143435140514321) = box22839_0_gram39_run0 :=
  box22839_0_gram39_run0_eq

private def box22839_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram39_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22839_0_gram39_left : Option (Grid 12) := box22839_0_gram39_leftRows.map Grid.ofRows
private theorem box22839_0_gram39_left_eq : splitChild? row22839Orientation.signs box22839_0_gram39_run0 0 0 0 5 (182539309728336) false = box22839_0_gram39_left := by decide +kernel

private def box22839_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram39_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22839_0_gram39_right : Option (Grid 12) := box22839_0_gram39_rightRows.map Grid.ofRows
private theorem box22839_0_gram39_right_eq : splitChild? row22839Orientation.signs box22839_0_gram39_run0 0 0 0 5 (182539309728336) true = box22839_0_gram39_right := by decide +kernel

private def box22839_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram39_left.bind (run row22839Orientation.signs 32 0xa598a5b6a6b585a4985384516541a5906490a640843065ba85a9a5b6a6b565936193a0839853614260428032857182719541a5906490a640634032402130a39871949754a3546193a083985397534253215391436042753280328271a0519541649043906340324021303210a598a398a354985342539543914360527351435140518531215065405310))).map Grid.toRows)
private def box22839_0_gram40_run0 : Option (Grid 12) := box22839_0_gram40_run0Rows.map Grid.ofRows
private theorem box22839_0_gram40_run0_eq : (box22839_0_gram39_left.bind (run row22839Orientation.signs 32 0xa598a5b6a6b585a4985384516541a5906490a640843065ba85a9a5b6a6b565936193a0839853614260428032857182719541a5906490a640634032402130a39871949754a3546193a083985397534253215391436042753280328271a0519541649043906340324021303210a598a398a354985342539543914360527351435140518531215065405310)) = box22839_0_gram40_run0 := by decide +kernel

private def box22839_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram40_run0.bind (run row22839Orientation.signs 32 0xa598a5b6a6b585a4985384516541a5906490a640843065ba85a9a5b6a6b565936193a0839853614260428032857182719541a5906490a640634032402130a39871949754a3546193a083))).map Grid.toRows)
private def box22839_0_gram40_run32 : Option (Grid 12) := box22839_0_gram40_run32Rows.map Grid.ofRows
private theorem box22839_0_gram40_run32_eq : (box22839_0_gram40_run0.bind (run row22839Orientation.signs 32 0xa598a5b6a6b585a4985384516541a5906490a640843065ba85a9a5b6a6b565936193a0839853614260428032857182719541a5906490a640634032402130a39871949754a3546193a083)) = box22839_0_gram40_run32 := by decide +kernel

private def box22839_0_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram40_run32.bind (run row22839Orientation.signs 5 0xa598a5b6a6b585a49853))).map Grid.toRows)
private def box22839_0_gram40_run64 : Option (Grid 12) := box22839_0_gram40_run64Rows.map Grid.ofRows
private theorem box22839_0_gram40_run64_eq : (box22839_0_gram40_run32.bind (run row22839Orientation.signs 5 0xa598a5b6a6b585a49853)) = box22839_0_gram40_run64 := by decide +kernel

private theorem box22839_0_gram40_run : box22839_0_gram39_left.bind (run row22839Orientation.signs 69 0xa598a5b6a6b585a4985384516541a5906490a640843065ba85a9a5b6a6b565936193a0839853614260428032857182719541a5906490a640634032402130a39871949754a3546193a083985397534253215391436042753280328271a0519541649043906340324021303210a598a398a354985342539543914360527351435140518531215065405310) = box22839_0_gram40_run64 :=
  run_from_eq row22839Orientation.signs 32 37 0xa598a5b6a6b585a4985384516541a5906490a640843065ba85a9a5b6a6b565936193a0839853614260428032857182719541a5906490a640634032402130a39871949754a3546193a083985397534253215391436042753280328271a0519541649043906340324021303210a598a398a354985342539543914360527351435140518531215065405310 box22839_0_gram40_run0_eq (run_from_eq row22839Orientation.signs 32 5 0xa598a5b6a6b585a4985384516541a5906490a640843065ba85a9a5b6a6b565936193a0839853614260428032857182719541a5906490a640634032402130a39871949754a3546193a083 box22839_0_gram40_run32_eq (box22839_0_gram40_run64_eq))

def box22839_0_gram40 : Tree 12 := .close 69 0xa598a5b6a6b585a4985384516541a5906490a640843065ba85a9a5b6a6b565936193a0839853614260428032857182719541a5906490a640634032402130a39871949754a3546193a083985397534253215391436042753280328271a0519541649043906340324021303210a598a398a354985342539543914360527351435140518531215065405310
private theorem box22839_0_gram40_checked : box22839_0_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram40_run (by decide +kernel)

private def box22839_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram39_right.bind (run row22839Orientation.signs 31 0x64a06490a098a6b5a09565938093985395439043504360424351a5419541534154314031649043906340a198409398534253954391439043435140515310))).map Grid.toRows)
private def box22839_0_gram41_run0 : Option (Grid 12) := box22839_0_gram41_run0Rows.map Grid.ofRows
private theorem box22839_0_gram41_run0_eq : (box22839_0_gram39_right.bind (run row22839Orientation.signs 31 0x64a06490a098a6b5a09565938093985395439043504360424351a5419541534154314031649043906340a198409398534253954391439043435140515310)) = box22839_0_gram41_run0 := by decide +kernel

private theorem box22839_0_gram41_run : box22839_0_gram39_right.bind (run row22839Orientation.signs 31 0x64a06490a098a6b5a09565938093985395439043504360424351a5419541534154314031649043906340a198409398534253954391439043435140515310) = box22839_0_gram41_run0 :=
  box22839_0_gram41_run0_eq

def box22839_0_gram41 : Tree 12 := .close 31 0x64a06490a098a6b5a09565938093985395439043504360424351a5419541534154314031649043906340a198409398534253954391439043435140515310
private theorem box22839_0_gram41_checked : box22839_0_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box22839_0_gram41_run (by decide +kernel)

def box22839_0_gram39 : Tree 12 := .split 12 0x954164906042a54143903240a15442539143435140514321 0 5 (182539309728336) box22839_0_gram40 box22839_0_gram41
private theorem box22839_0_gram39_checked : box22839_0_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box22839_0_gram39_run box22839_0_gram39_left_eq box22839_0_gram39_right_eq box22839_0_gram40_checked box22839_0_gram41_checked

private def box22839_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram38_right.bind (run row22839Orientation.signs 32 0x32a7a2b6b296a6b5a2b5b9a5a395b295a974a67495746593975376426542634275325432a7819581a5415341649043909240324085a9a798a598a398a1989875437591759574537497547354a154425391434051a54175414321))).map Grid.toRows)
private def box22839_0_gram42_run0 : Option (Grid 12) := box22839_0_gram42_run0Rows.map Grid.ofRows
private theorem box22839_0_gram42_run0_eq : (box22839_0_gram38_right.bind (run row22839Orientation.signs 32 0x32a7a2b6b296a6b5a2b5b9a5a395b295a974a67495746593975376426542634275325432a7819581a5415341649043909240324085a9a798a598a398a1989875437591759574537497547354a154425391434051a54175414321)) = box22839_0_gram42_run0 := by decide +kernel

private def box22839_0_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram42_run0.bind (run row22839Orientation.signs 13 0x32a7a2b6b296a6b5a2b5b9a5a395b295a974a674957465939753))).map Grid.toRows)
private def box22839_0_gram42_run32 : Option (Grid 12) := box22839_0_gram42_run32Rows.map Grid.ofRows
private theorem box22839_0_gram42_run32_eq : (box22839_0_gram42_run0.bind (run row22839Orientation.signs 13 0x32a7a2b6b296a6b5a2b5b9a5a395b295a974a674957465939753)) = box22839_0_gram42_run32 := by decide +kernel

private theorem box22839_0_gram42_run : box22839_0_gram38_right.bind (run row22839Orientation.signs 45 0x32a7a2b6b296a6b5a2b5b9a5a395b295a974a67495746593975376426542634275325432a7819581a5415341649043909240324085a9a798a598a398a1989875437591759574537497547354a154425391434051a54175414321) = box22839_0_gram42_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x32a7a2b6b296a6b5a2b5b9a5a395b295a974a67495746593975376426542634275325432a7819581a5415341649043909240324085a9a798a598a398a1989875437591759574537497547354a154425391434051a54175414321 box22839_0_gram42_run0_eq (box22839_0_gram42_run32_eq)

def box22839_0_gram42 : Tree 12 := .close 45 0x32a7a2b6b296a6b5a2b5b9a5a395b295a974a67495746593975376426542634275325432a7819581a5415341649043909240324085a9a798a598a398a1989875437591759574537497547354a154425391434051a54175414321
private theorem box22839_0_gram42_checked : box22839_0_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box22839_0_gram42_run (by decide +kernel)

def box22839_0_gram38 : Tree 12 := .split 4 0x4390425395305310 4 5 (180948164742201) box22839_0_gram39 box22839_0_gram42
private theorem box22839_0_gram38_checked : box22839_0_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram38_run box22839_0_gram38_left_eq box22839_0_gram38_right_eq box22839_0_gram39_checked box22839_0_gram42_checked

def box22839_0_gram36 : Tree 12 := .split 3 0x4375a154a541 0 5 (160921300411226) box22839_0_gram37 box22839_0_gram38
theorem box22839_0_gram36_checked : box22839_0_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram36_run box22839_0_gram36_left_eq box22839_0_gram36_right_eq box22839_0_gram37_checked box22839_0_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
