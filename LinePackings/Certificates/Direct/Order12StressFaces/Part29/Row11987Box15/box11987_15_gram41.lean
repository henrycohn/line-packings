module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.Bounds

/-! # Gram checks for row 11987 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram1_right.bind (run row11987Orientation.signs 10 0x53a8b085a085b875a875b0755480847087505120))).map Grid.toRows)
private def box11987_15_gram41_run0 : Option (Grid 12) := box11987_15_gram41_run0Rows.map Grid.ofRows
private theorem box11987_15_gram41_run0_eq : (box11987_15_gram1_right.bind (run row11987Orientation.signs 10 0x53a8b085a085b875a875b0755480847087505120)) = box11987_15_gram41_run0 := by decide +kernel

private theorem box11987_15_gram41_run : box11987_15_gram1_right.bind (run row11987Orientation.signs 10 0x53a8b085a085b875a875b0755480847087505120) = box11987_15_gram41_run0 :=
  box11987_15_gram41_run0_eq

private def box11987_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram41_run0 0 0 0 7 (67932348233847) false).map Grid.toRows)
private def box11987_15_gram41_left : Option (Grid 12) := box11987_15_gram41_leftRows.map Grid.ofRows
private theorem box11987_15_gram41_left_eq : splitChild? row11987Orientation.signs box11987_15_gram41_run0 0 0 0 7 (67932348233847) false = box11987_15_gram41_left := by decide +kernel

private def box11987_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram41_run0 0 0 0 7 (67932348233847) true).map Grid.toRows)
private def box11987_15_gram41_right : Option (Grid 12) := box11987_15_gram41_rightRows.map Grid.ofRows
private theorem box11987_15_gram41_right_eq : splitChild? row11987Orientation.signs box11987_15_gram41_run0 0 0 0 7 (67932348233847) true = box11987_15_gram41_right := by decide +kernel

private def box11987_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram41_left.bind (run row11987Orientation.signs 2 0x42102170))).map Grid.toRows)
private def box11987_15_gram42_run0 : Option (Grid 12) := box11987_15_gram42_run0Rows.map Grid.ofRows
private theorem box11987_15_gram42_run0_eq : (box11987_15_gram41_left.bind (run row11987Orientation.signs 2 0x42102170)) = box11987_15_gram42_run0 := by decide +kernel

private theorem box11987_15_gram42_run : box11987_15_gram41_left.bind (run row11987Orientation.signs 2 0x42102170) = box11987_15_gram42_run0 :=
  box11987_15_gram42_run0_eq

private def box11987_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram42_run0 0 0 0 5 (140358837868598) false).map Grid.toRows)
private def box11987_15_gram42_left : Option (Grid 12) := box11987_15_gram42_leftRows.map Grid.ofRows
private theorem box11987_15_gram42_left_eq : splitChild? row11987Orientation.signs box11987_15_gram42_run0 0 0 0 5 (140358837868598) false = box11987_15_gram42_left := by decide +kernel

private def box11987_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram42_run0 0 0 0 5 (140358837868598) true).map Grid.toRows)
private def box11987_15_gram42_right : Option (Grid 12) := box11987_15_gram42_rightRows.map Grid.ofRows
private theorem box11987_15_gram42_right_eq : splitChild? row11987Orientation.signs box11987_15_gram42_run0 0 0 0 5 (140358837868598) true = box11987_15_gram42_right := by decide +kernel

private theorem box11987_15_gram43_run : box11987_15_gram42_left.bind (run row11987Orientation.signs 0 0x0) = box11987_15_gram42_left :=
  run_from_zero row11987Orientation.signs 0 box11987_15_gram42_left

private def box11987_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram42_left 0 0 0 7 (50843115905369) false).map Grid.toRows)
private def box11987_15_gram43_left : Option (Grid 12) := box11987_15_gram43_leftRows.map Grid.ofRows
private theorem box11987_15_gram43_left_eq : splitChild? row11987Orientation.signs box11987_15_gram42_left 0 0 0 7 (50843115905369) false = box11987_15_gram43_left := by decide +kernel

private def box11987_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram42_left 0 0 0 7 (50843115905369) true).map Grid.toRows)
private def box11987_15_gram43_right : Option (Grid 12) := box11987_15_gram43_rightRows.map Grid.ofRows
private theorem box11987_15_gram43_right_eq : splitChild? row11987Orientation.signs box11987_15_gram42_left 0 0 0 7 (50843115905369) true = box11987_15_gram43_right := by decide +kernel

private def box11987_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram43_left.bind (run row11987Orientation.signs 10 0xb1a45174a183817054ba8073b470b07540717130))).map Grid.toRows)
private def box11987_15_gram44_run0 : Option (Grid 12) := box11987_15_gram44_run0Rows.map Grid.ofRows
private theorem box11987_15_gram44_run0_eq : (box11987_15_gram43_left.bind (run row11987Orientation.signs 10 0xb1a45174a183817054ba8073b470b07540717130)) = box11987_15_gram44_run0 := by decide +kernel

private theorem box11987_15_gram44_run : box11987_15_gram43_left.bind (run row11987Orientation.signs 10 0xb1a45174a183817054ba8073b470b07540717130) = box11987_15_gram44_run0 :=
  box11987_15_gram44_run0_eq

private def box11987_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram44_run0 0 0 0 5 (127163162286627) false).map Grid.toRows)
private def box11987_15_gram44_left : Option (Grid 12) := box11987_15_gram44_leftRows.map Grid.ofRows
private theorem box11987_15_gram44_left_eq : splitChild? row11987Orientation.signs box11987_15_gram44_run0 0 0 0 5 (127163162286627) false = box11987_15_gram44_left := by decide +kernel

private def box11987_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram44_run0 0 0 0 5 (127163162286627) true).map Grid.toRows)
private def box11987_15_gram44_right : Option (Grid 12) := box11987_15_gram44_rightRows.map Grid.ofRows
private theorem box11987_15_gram44_right_eq : splitChild? row11987Orientation.signs box11987_15_gram44_run0 0 0 0 5 (127163162286627) true = box11987_15_gram44_right := by decide +kernel

private def box11987_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram44_left.bind (run row11987Orientation.signs 7 0x4385537474504310847540755470))).map Grid.toRows)
private def box11987_15_gram45_run0 : Option (Grid 12) := box11987_15_gram45_run0Rows.map Grid.ofRows
private theorem box11987_15_gram45_run0_eq : (box11987_15_gram44_left.bind (run row11987Orientation.signs 7 0x4385537474504310847540755470)) = box11987_15_gram45_run0 := by decide +kernel

private theorem box11987_15_gram45_run : box11987_15_gram44_left.bind (run row11987Orientation.signs 7 0x4385537474504310847540755470) = box11987_15_gram45_run0 :=
  box11987_15_gram45_run0_eq

def box11987_15_gram45 : Tree 12 := .close 7 0x4385537474504310847540755470
private theorem box11987_15_gram45_checked : box11987_15_gram45.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram45_run (by decide +kernel)

private def box11987_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram44_right.bind (run row11987Orientation.signs 32 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b875517460748254b154b0547183807360b242714071b25176b0b17051702170b45082508730813074ba54ba80b5b2857285b085b875b1a451748254b054a18371835183807360b26072b251548084704270b17081702170b450825087308130513053a8a3b780b540b5b385b285b085b875a875b375b154b054518380735370875082507250))).map Grid.toRows)
private def box11987_15_gram46_run0 : Option (Grid 12) := box11987_15_gram46_run0Rows.map Grid.ofRows
private theorem box11987_15_gram46_run0_eq : (box11987_15_gram44_right.bind (run row11987Orientation.signs 32 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b875517460748254b154b0547183807360b242714071b25176b0b17051702170b45082508730813074ba54ba80b5b2857285b085b875b1a451748254b054a18371835183807360b26072b251548084704270b17081702170b450825087308130513053a8a3b780b540b5b385b285b085b875a875b375b154b054518380735370875082507250)) = box11987_15_gram46_run0 := by decide +kernel

private def box11987_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram46_run0.bind (run row11987Orientation.signs 32 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b875517460748254b154b0547183807360b242714071b25176b0b17051702170b45082508730813074ba54ba80b5b2857285b085b875b1a451748254b054a183718351838073))).map Grid.toRows)
private def box11987_15_gram46_run32 : Option (Grid 12) := box11987_15_gram46_run32Rows.map Grid.ofRows
private theorem box11987_15_gram46_run32_eq : (box11987_15_gram46_run0.bind (run row11987Orientation.signs 32 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b875517460748254b154b0547183807360b242714071b25176b0b17051702170b45082508730813074ba54ba80b5b2857285b085b875b1a451748254b054a183718351838073)) = box11987_15_gram46_run32 := by decide +kernel

private def box11987_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram46_run32.bind (run row11987Orientation.signs 23 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b87551746074))).map Grid.toRows)
private def box11987_15_gram46_run64 : Option (Grid 12) := box11987_15_gram46_run64Rows.map Grid.ofRows
private theorem box11987_15_gram46_run64_eq : (box11987_15_gram46_run32.bind (run row11987Orientation.signs 23 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b87551746074)) = box11987_15_gram46_run64 := by decide +kernel

private theorem box11987_15_gram46_run : box11987_15_gram44_right.bind (run row11987Orientation.signs 87 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b875517460748254b154b0547183807360b242714071b25176b0b17051702170b45082508730813074ba54ba80b5b2857285b085b875b1a451748254b054a18371835183807360b26072b251548084704270b17081702170b450825087308130513053a8a3b780b540b5b385b285b085b875a875b375b154b054518380735370875082507250) = box11987_15_gram46_run64 :=
  run_from_eq row11987Orientation.signs 32 55 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b875517460748254b154b0547183807360b242714071b25176b0b17051702170b45082508730813074ba54ba80b5b2857285b085b875b1a451748254b054a18371835183807360b26072b251548084704270b17081702170b450825087308130513053a8a3b780b540b5b385b285b085b875a875b375b154b054518380735370875082507250 box11987_15_gram46_run0_eq (run_from_eq row11987Orientation.signs 32 23 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b875517460748254b154b0547183807360b242714071b25176b0b17051702170b45082508730813074ba54ba80b5b2857285b085b875b1a451748254b054a183718351838073 box11987_15_gram46_run32_eq (box11987_15_gram46_run64_eq))

def box11987_15_gram46 : Tree 12 := .close 87 0xb08680b58694b05460b24071b25186b0b48084706470b1702170845054ba80b540b5b2857285b085b875517460748254b154b0547183807360b242714071b25176b0b17051702170b45082508730813074ba54ba80b5b2857285b085b875b1a451748254b054a18371835183807360b26072b251548084704270b17081702170b450825087308130513053a8a3b780b540b5b385b285b085b875a875b375b154b054518380735370875082507250
private theorem box11987_15_gram46_checked : box11987_15_gram46.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram46_run (by decide +kernel)

def box11987_15_gram44 : Tree 12 := .split 10 0xb1a45174a183817054ba8073b470b07540717130 0 5 (127163162286627) box11987_15_gram45 box11987_15_gram46
private theorem box11987_15_gram44_checked : box11987_15_gram44.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram44_run box11987_15_gram44_left_eq box11987_15_gram44_right_eq box11987_15_gram45_checked box11987_15_gram46_checked

private def box11987_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram43_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054b470534054ba53a8a8754071b47087507130))).map Grid.toRows)
private def box11987_15_gram47_run0 : Option (Grid 12) := box11987_15_gram47_run0Rows.map Grid.ofRows
private theorem box11987_15_gram47_run0_eq : (box11987_15_gram43_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054b470534054ba53a8a8754071b47087507130)) = box11987_15_gram47_run0 := by decide +kernel

private theorem box11987_15_gram47_run : box11987_15_gram43_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054b470534054ba53a8a8754071b47087507130) = box11987_15_gram47_run0 :=
  box11987_15_gram47_run0_eq

private def box11987_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram47_run0 0 0 0 5 (127163162286627) false).map Grid.toRows)
private def box11987_15_gram47_left : Option (Grid 12) := box11987_15_gram47_leftRows.map Grid.ofRows
private theorem box11987_15_gram47_left_eq : splitChild? row11987Orientation.signs box11987_15_gram47_run0 0 0 0 5 (127163162286627) false = box11987_15_gram47_left := by decide +kernel

private def box11987_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram47_run0 0 0 0 5 (127163162286627) true).map Grid.toRows)
private def box11987_15_gram47_right : Option (Grid 12) := box11987_15_gram47_rightRows.map Grid.ofRows
private theorem box11987_15_gram47_right_eq : splitChild? row11987Orientation.signs box11987_15_gram47_run0 0 0 0 5 (127163162286627) true = box11987_15_gram47_right := by decide +kernel

private def box11987_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram47_left.bind (run row11987Orientation.signs 12 0x51b8b1a490a4a1838170b8508450a0b780b5b054b45054ba))).map Grid.toRows)
private def box11987_15_gram48_run0 : Option (Grid 12) := box11987_15_gram48_run0Rows.map Grid.ofRows
private theorem box11987_15_gram48_run0_eq : (box11987_15_gram47_left.bind (run row11987Orientation.signs 12 0x51b8b1a490a4a1838170b8508450a0b780b5b054b45054ba)) = box11987_15_gram48_run0 := by decide +kernel

private theorem box11987_15_gram48_run : box11987_15_gram47_left.bind (run row11987Orientation.signs 12 0x51b8b1a490a4a1838170b8508450a0b780b5b054b45054ba) = box11987_15_gram48_run0 :=
  box11987_15_gram48_run0_eq

private def box11987_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram48_run0 0 0 0 7 (59387732069608) false).map Grid.toRows)
private def box11987_15_gram48_left : Option (Grid 12) := box11987_15_gram48_leftRows.map Grid.ofRows
private theorem box11987_15_gram48_left_eq : splitChild? row11987Orientation.signs box11987_15_gram48_run0 0 0 0 7 (59387732069608) false = box11987_15_gram48_left := by decide +kernel

private def box11987_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram48_run0 0 0 0 7 (59387732069608) true).map Grid.toRows)
private def box11987_15_gram48_right : Option (Grid 12) := box11987_15_gram48_rightRows.map Grid.ofRows
private theorem box11987_15_gram48_right_eq : splitChild? row11987Orientation.signs box11987_15_gram48_run0 0 0 0 7 (59387732069608) true = box11987_15_gram48_right := by decide +kernel

private def box11987_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram48_left.bind (run row11987Orientation.signs 32 0xb08680b586946074b05460b26472b25176b0b4708470647054704270b175b07540755174b154b05476b260b260724071b451b25142515470b17051702170745072507130))).map Grid.toRows)
private def box11987_15_gram49_run0 : Option (Grid 12) := box11987_15_gram49_run0Rows.map Grid.ofRows
private theorem box11987_15_gram49_run0_eq : (box11987_15_gram48_left.bind (run row11987Orientation.signs 32 0xb08680b586946074b05460b26472b25176b0b4708470647054704270b175b07540755174b154b05476b260b260724071b451b25142515470b17051702170745072507130)) = box11987_15_gram49_run0 := by decide +kernel

private def box11987_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram49_run0.bind (run row11987Orientation.signs 2 0xb08680b5))).map Grid.toRows)
private def box11987_15_gram49_run32 : Option (Grid 12) := box11987_15_gram49_run32Rows.map Grid.ofRows
private theorem box11987_15_gram49_run32_eq : (box11987_15_gram49_run0.bind (run row11987Orientation.signs 2 0xb08680b5)) = box11987_15_gram49_run32 := by decide +kernel

private theorem box11987_15_gram49_run : box11987_15_gram48_left.bind (run row11987Orientation.signs 34 0xb08680b586946074b05460b26472b25176b0b4708470647054704270b175b07540755174b154b05476b260b260724071b451b25142515470b17051702170745072507130) = box11987_15_gram49_run32 :=
  run_from_eq row11987Orientation.signs 32 2 0xb08680b586946074b05460b26472b25176b0b4708470647054704270b175b07540755174b154b05476b260b260724071b451b25142515470b17051702170745072507130 box11987_15_gram49_run0_eq (box11987_15_gram49_run32_eq)

def box11987_15_gram49 : Tree 12 := .close 34 0xb08680b586946074b05460b26472b25176b0b4708470647054704270b175b07540755174b154b05476b260b260724071b451b25142515470b17051702170745072507130
private theorem box11987_15_gram49_checked : box11987_15_gram49.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram49_run (by decide +kernel)

private def box11987_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram48_right.bind (run row11987Orientation.signs 30 0x429892b6b985928582544271b25195808470b17051708450825051b895a880b5b875a875b1a490845174b054a1834071847081702170875072507130))).map Grid.toRows)
private def box11987_15_gram50_run0 : Option (Grid 12) := box11987_15_gram50_run0Rows.map Grid.ofRows
private theorem box11987_15_gram50_run0_eq : (box11987_15_gram48_right.bind (run row11987Orientation.signs 30 0x429892b6b985928582544271b25195808470b17051708450825051b895a880b5b875a875b1a490845174b054a1834071847081702170875072507130)) = box11987_15_gram50_run0 := by decide +kernel

private theorem box11987_15_gram50_run : box11987_15_gram48_right.bind (run row11987Orientation.signs 30 0x429892b6b985928582544271b25195808470b17051708450825051b895a880b5b875a875b1a490845174b054a1834071847081702170875072507130) = box11987_15_gram50_run0 :=
  box11987_15_gram50_run0_eq

def box11987_15_gram50 : Tree 12 := .close 30 0x429892b6b985928582544271b25195808470b17051708450825051b895a880b5b875a875b1a490845174b054a1834071847081702170875072507130
private theorem box11987_15_gram50_checked : box11987_15_gram50.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram50_run (by decide +kernel)

def box11987_15_gram48 : Tree 12 := .split 12 0x51b8b1a490a4a1838170b8508450a0b780b5b054b45054ba 0 7 (59387732069608) box11987_15_gram49 box11987_15_gram50
private theorem box11987_15_gram48_checked : box11987_15_gram48.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram48_run box11987_15_gram48_left_eq box11987_15_gram48_right_eq box11987_15_gram49_checked box11987_15_gram50_checked

private def box11987_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram47_right.bind (run row11987Orientation.signs 25 0xb096b985908460b260724071958084708450b25095a890a880b570a5b285b085a085b875a875b07590848470875084508250))).map Grid.toRows)
private def box11987_15_gram51_run0 : Option (Grid 12) := box11987_15_gram51_run0Rows.map Grid.ofRows
private theorem box11987_15_gram51_run0_eq : (box11987_15_gram47_right.bind (run row11987Orientation.signs 25 0xb096b985908460b260724071958084708450b25095a890a880b570a5b285b085a085b875a875b07590848470875084508250)) = box11987_15_gram51_run0 := by decide +kernel

private theorem box11987_15_gram51_run : box11987_15_gram47_right.bind (run row11987Orientation.signs 25 0xb096b985908460b260724071958084708450b25095a890a880b570a5b285b085a085b875a875b07590848470875084508250) = box11987_15_gram51_run0 :=
  box11987_15_gram51_run0_eq

def box11987_15_gram51 : Tree 12 := .close 25 0xb096b985908460b260724071958084708450b25095a890a880b570a5b285b085a085b875a875b07590848470875084508250
private theorem box11987_15_gram51_checked : box11987_15_gram51.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram51_run (by decide +kernel)

def box11987_15_gram47 : Tree 12 := .split 16 0x90a4a983a3b7a0b780b5b375b054b470534054ba53a8a8754071b47087507130 0 5 (127163162286627) box11987_15_gram48 box11987_15_gram51
private theorem box11987_15_gram47_checked : box11987_15_gram47.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram47_run box11987_15_gram47_left_eq box11987_15_gram47_right_eq box11987_15_gram48_checked box11987_15_gram51_checked

def box11987_15_gram43 : Tree 12 := .split 0 0x0 0 7 (50843115905369) box11987_15_gram44 box11987_15_gram47
private theorem box11987_15_gram43_checked : box11987_15_gram43.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram43_run box11987_15_gram43_left_eq box11987_15_gram43_right_eq box11987_15_gram44_checked box11987_15_gram47_checked

private def box11987_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram42_right.bind (run row11987Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11987_15_gram52_run0 : Option (Grid 12) := box11987_15_gram52_run0Rows.map Grid.ofRows
private theorem box11987_15_gram52_run0_eq : (box11987_15_gram42_right.bind (run row11987Orientation.signs 1 0x5130)) = box11987_15_gram52_run0 := by decide +kernel

private theorem box11987_15_gram52_run : box11987_15_gram42_right.bind (run row11987Orientation.signs 1 0x5130) = box11987_15_gram52_run0 :=
  box11987_15_gram52_run0_eq

def box11987_15_gram52 : Tree 12 := .close 1 0x5130
private theorem box11987_15_gram52_checked : box11987_15_gram52.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram52_run (by decide +kernel)

def box11987_15_gram42 : Tree 12 := .split 2 0x42102170 0 5 (140358837868598) box11987_15_gram43 box11987_15_gram52
private theorem box11987_15_gram42_checked : box11987_15_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram42_run box11987_15_gram42_left_eq box11987_15_gram42_right_eq box11987_15_gram43_checked box11987_15_gram52_checked

private def box11987_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram41_right.bind (run row11987Orientation.signs 32 0x908484ba90a4a980b48090a44071a980713084ba74baa0b780b570a5b07590a44071a980b480713084ba74ba50b880b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a4a98342a0a25095a853a8a0b750b7b875a875b07540718750))).map Grid.toRows)
private def box11987_15_gram53_run0 : Option (Grid 12) := box11987_15_gram53_run0Rows.map Grid.ofRows
private theorem box11987_15_gram53_run0_eq : (box11987_15_gram41_right.bind (run row11987Orientation.signs 32 0x908484ba90a4a980b48090a44071a980713084ba74baa0b780b570a5b07590a44071a980b480713084ba74ba50b880b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a4a98342a0a25095a853a8a0b750b7b875a875b07540718750)) = box11987_15_gram53_run0 := by decide +kernel

private def box11987_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram53_run0.bind (run row11987Orientation.signs 29 0x908484ba90a4a980b48090a44071a980713084ba74baa0b780b570a5b07590a44071a980b480713084ba74ba50b880b570a5b07590a44071a980))).map Grid.toRows)
private def box11987_15_gram53_run32 : Option (Grid 12) := box11987_15_gram53_run32Rows.map Grid.ofRows
private theorem box11987_15_gram53_run32_eq : (box11987_15_gram53_run0.bind (run row11987Orientation.signs 29 0x908484ba90a4a980b48090a44071a980713084ba74baa0b780b570a5b07590a44071a980b480713084ba74ba50b880b570a5b07590a44071a980)) = box11987_15_gram53_run32 := by decide +kernel

private theorem box11987_15_gram53_run : box11987_15_gram41_right.bind (run row11987Orientation.signs 61 0x908484ba90a4a980b48090a44071a980713084ba74baa0b780b570a5b07590a44071a980b480713084ba74ba50b880b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a4a98342a0a25095a853a8a0b750b7b875a875b07540718750) = box11987_15_gram53_run32 :=
  run_from_eq row11987Orientation.signs 32 29 0x908484ba90a4a980b48090a44071a980713084ba74baa0b780b570a5b07590a44071a980b480713084ba74ba50b880b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a4a98342a0a25095a853a8a0b750b7b875a875b07540718750 box11987_15_gram53_run0_eq (box11987_15_gram53_run32_eq)

private def box11987_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram53_run32 0 0 0 5 (127308208067547) false).map Grid.toRows)
private def box11987_15_gram53_left : Option (Grid 12) := box11987_15_gram53_leftRows.map Grid.ofRows
private theorem box11987_15_gram53_left_eq : splitChild? row11987Orientation.signs box11987_15_gram53_run32 0 0 0 5 (127308208067547) false = box11987_15_gram53_left := by decide +kernel

private def box11987_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram53_run32 0 0 0 5 (127308208067547) true).map Grid.toRows)
private def box11987_15_gram53_right : Option (Grid 12) := box11987_15_gram53_rightRows.map Grid.ofRows
private theorem box11987_15_gram53_right_eq : splitChild? row11987Orientation.signs box11987_15_gram53_run32 0 0 0 5 (127308208067547) true = box11987_15_gram53_right := by decide +kernel

private def box11987_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram53_left.bind (run row11987Orientation.signs 32 0x4092905292a0a940429892b6b98592859084905240719580b250a25082504250713084ba74ba54ba92b682a570a5b985b075a07590849580b4808450b250a250))).map Grid.toRows)
private def box11987_15_gram54_run0 : Option (Grid 12) := box11987_15_gram54_run0Rows.map Grid.ofRows
private theorem box11987_15_gram54_run0_eq : (box11987_15_gram53_left.bind (run row11987Orientation.signs 32 0x4092905292a0a940429892b6b98592859084905240719580b250a25082504250713084ba74ba54ba92b682a570a5b985b075a07590849580b4808450b250a250)) = box11987_15_gram54_run0 := by decide +kernel

private theorem box11987_15_gram54_run : box11987_15_gram53_left.bind (run row11987Orientation.signs 32 0x4092905292a0a940429892b6b98592859084905240719580b250a25082504250713084ba74ba54ba92b682a570a5b985b075a07590849580b4808450b250a250) = box11987_15_gram54_run0 :=
  box11987_15_gram54_run0_eq

def box11987_15_gram54 : Tree 12 := .close 32 0x4092905292a0a940429892b6b98592859084905240719580b250a25082504250713084ba74ba54ba92b682a570a5b985b075a07590849580b4808450b250a250
private theorem box11987_15_gram54_checked : box11987_15_gram54.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram54_run (by decide +kernel)

private def box11987_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram53_right.bind (run row11987Orientation.signs 1 0x7350))).map Grid.toRows)
private def box11987_15_gram55_run0 : Option (Grid 12) := box11987_15_gram55_run0Rows.map Grid.ofRows
private theorem box11987_15_gram55_run0_eq : (box11987_15_gram53_right.bind (run row11987Orientation.signs 1 0x7350)) = box11987_15_gram55_run0 := by decide +kernel

private theorem box11987_15_gram55_run : box11987_15_gram53_right.bind (run row11987Orientation.signs 1 0x7350) = box11987_15_gram55_run0 :=
  box11987_15_gram55_run0_eq

def box11987_15_gram55 : Tree 12 := .close 1 0x7350
private theorem box11987_15_gram55_checked : box11987_15_gram55.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram55_run (by decide +kernel)

def box11987_15_gram53 : Tree 12 := .split 61 0x908484ba90a4a980b48090a44071a980713084ba74baa0b780b570a5b07590a44071a980b480713084ba74ba50b880b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a44071a980b480713084ba50b8a0b780b570a5b07590a4a98342a0a25095a853a8a0b750b7b875a875b07540718750 0 5 (127308208067547) box11987_15_gram54 box11987_15_gram55
private theorem box11987_15_gram53_checked : box11987_15_gram53.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram53_run box11987_15_gram53_left_eq box11987_15_gram53_right_eq box11987_15_gram54_checked box11987_15_gram55_checked

def box11987_15_gram41 : Tree 12 := .split 10 0x53a8b085a085b875a875b0755480847087505120 0 7 (67932348233847) box11987_15_gram42 box11987_15_gram53
theorem box11987_15_gram41_checked : box11987_15_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram41_run box11987_15_gram41_left_eq box11987_15_gram41_right_eq box11987_15_gram42_checked box11987_15_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
