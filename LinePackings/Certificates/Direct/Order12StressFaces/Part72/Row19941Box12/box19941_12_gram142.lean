module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_12_gram142_run : box19941_12_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram2_right

private def box19941_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram2_right 0 0 1 11 (66595385197877) false).map Grid.toRows)
private def box19941_12_gram142_left : Option (Grid 12) := box19941_12_gram142_leftRows.map Grid.ofRows
private theorem box19941_12_gram142_left_eq : splitChild? row19941Orientation.signs box19941_12_gram2_right 0 0 1 11 (66595385197877) false = box19941_12_gram142_left := by decide +kernel

private def box19941_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram2_right 0 0 1 11 (66595385197877) true).map Grid.toRows)
private def box19941_12_gram142_right : Option (Grid 12) := box19941_12_gram142_rightRows.map Grid.ofRows
private theorem box19941_12_gram142_right_eq : splitChild? row19941Orientation.signs box19941_12_gram2_right 0 0 1 11 (66595385197877) true = box19941_12_gram142_right := by decide +kernel

private def box19941_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram142_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_12_gram143_run0 : Option (Grid 12) := box19941_12_gram143_run0Rows.map Grid.ofRows
private theorem box19941_12_gram143_run0_eq : (box19941_12_gram142_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_12_gram143_run0 := by decide +kernel

private theorem box19941_12_gram143_run : box19941_12_gram142_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_12_gram143_run0 :=
  box19941_12_gram143_run0_eq

private def box19941_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram143_run0 0 0 3 11 (-159657939421677) false).map Grid.toRows)
private def box19941_12_gram143_left : Option (Grid 12) := box19941_12_gram143_leftRows.map Grid.ofRows
private theorem box19941_12_gram143_left_eq : splitChild? row19941Orientation.signs box19941_12_gram143_run0 0 0 3 11 (-159657939421677) false = box19941_12_gram143_left := by decide +kernel

private def box19941_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram143_run0 0 0 3 11 (-159657939421677) true).map Grid.toRows)
private def box19941_12_gram143_right : Option (Grid 12) := box19941_12_gram143_rightRows.map Grid.ofRows
private theorem box19941_12_gram143_right_eq : splitChild? row19941Orientation.signs box19941_12_gram143_run0 0 0 3 11 (-159657939421677) true = box19941_12_gram143_right := by decide +kernel

private def box19941_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram143_left.bind (run row19941Orientation.signs 13 0x2153536265322130632032102153536263756571754174bab731))).map Grid.toRows)
private def box19941_12_gram144_run0 : Option (Grid 12) := box19941_12_gram144_run0Rows.map Grid.ofRows
private theorem box19941_12_gram144_run0_eq : (box19941_12_gram143_left.bind (run row19941Orientation.signs 13 0x2153536265322130632032102153536263756571754174bab731)) = box19941_12_gram144_run0 := by decide +kernel

private theorem box19941_12_gram144_run : box19941_12_gram143_left.bind (run row19941Orientation.signs 13 0x2153536265322130632032102153536263756571754174bab731) = box19941_12_gram144_run0 :=
  box19941_12_gram144_run0_eq

def box19941_12_gram144 : Tree 12 := .close 13 0x2153536265322130632032102153536263756571754174bab731
private theorem box19941_12_gram144_checked : box19941_12_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram144_run (by decide +kernel)

private def box19941_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram143_right.bind (run row19941Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box19941_12_gram145_run0 : Option (Grid 12) := box19941_12_gram145_run0Rows.map Grid.ofRows
private theorem box19941_12_gram145_run0_eq : (box19941_12_gram143_right.bind (run row19941Orientation.signs 1 0x87b3)) = box19941_12_gram145_run0 := by decide +kernel

private theorem box19941_12_gram145_run : box19941_12_gram143_right.bind (run row19941Orientation.signs 1 0x87b3) = box19941_12_gram145_run0 :=
  box19941_12_gram145_run0_eq

private def box19941_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram145_run0 0 0 4 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram145_left : Option (Grid 12) := box19941_12_gram145_leftRows.map Grid.ofRows
private theorem box19941_12_gram145_left_eq : splitChild? row19941Orientation.signs box19941_12_gram145_run0 0 0 4 11 (159657939421676) false = box19941_12_gram145_left := by decide +kernel

private def box19941_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram145_run0 0 0 4 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram145_right : Option (Grid 12) := box19941_12_gram145_rightRows.map Grid.ofRows
private theorem box19941_12_gram145_right_eq : splitChild? row19941Orientation.signs box19941_12_gram145_run0 0 0 4 11 (159657939421676) true = box19941_12_gram145_right := by decide +kernel

private def box19941_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram145_left.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_12_gram146_run0 : Option (Grid 12) := box19941_12_gram146_run0Rows.map Grid.ofRows
private theorem box19941_12_gram146_run0_eq : (box19941_12_gram145_left.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_12_gram146_run0 := by decide +kernel

private theorem box19941_12_gram146_run : box19941_12_gram145_left.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_12_gram146_run0 :=
  box19941_12_gram146_run0_eq

private def box19941_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram146_run0 0 0 3 11 (-136392300865727) false).map Grid.toRows)
private def box19941_12_gram146_left : Option (Grid 12) := box19941_12_gram146_leftRows.map Grid.ofRows
private theorem box19941_12_gram146_left_eq : splitChild? row19941Orientation.signs box19941_12_gram146_run0 0 0 3 11 (-136392300865727) false = box19941_12_gram146_left := by decide +kernel

private def box19941_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram146_run0 0 0 3 11 (-136392300865727) true).map Grid.toRows)
private def box19941_12_gram146_right : Option (Grid 12) := box19941_12_gram146_rightRows.map Grid.ofRows
private theorem box19941_12_gram146_right_eq : splitChild? row19941Orientation.signs box19941_12_gram146_run0 0 0 3 11 (-136392300865727) true = box19941_12_gram146_right := by decide +kernel

private def box19941_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram146_left.bind (run row19941Orientation.signs 4 0xb1a7b74174bab731))).map Grid.toRows)
private def box19941_12_gram147_run0 : Option (Grid 12) := box19941_12_gram147_run0Rows.map Grid.ofRows
private theorem box19941_12_gram147_run0_eq : (box19941_12_gram146_left.bind (run row19941Orientation.signs 4 0xb1a7b74174bab731)) = box19941_12_gram147_run0 := by decide +kernel

private theorem box19941_12_gram147_run : box19941_12_gram146_left.bind (run row19941Orientation.signs 4 0xb1a7b74174bab731) = box19941_12_gram147_run0 :=
  box19941_12_gram147_run0_eq

def box19941_12_gram147 : Tree 12 := .close 4 0xb1a7b74174bab731
private theorem box19941_12_gram147_checked : box19941_12_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram146_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram147_run (by decide +kernel)

private theorem box19941_12_gram148_run : box19941_12_gram146_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram146_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram146_right

private def box19941_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram146_right 0 0 1 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram148_left : Option (Grid 12) := box19941_12_gram148_leftRows.map Grid.ofRows
private theorem box19941_12_gram148_left_eq : splitChild? row19941Orientation.signs box19941_12_gram146_right 0 0 1 11 (43329746641927) false = box19941_12_gram148_left := by decide +kernel

private def box19941_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram146_right 0 0 1 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram148_right : Option (Grid 12) := box19941_12_gram148_rightRows.map Grid.ofRows
private theorem box19941_12_gram148_right_eq : splitChild? row19941Orientation.signs box19941_12_gram146_right 0 0 1 11 (43329746641927) true = box19941_12_gram148_right := by decide +kernel

private def box19941_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram148_left.bind (run row19941Orientation.signs 32 0x619891b78197b98791878196918697858675817561759765876575b4b7a491a48694a9749574976487b371b384536453615395436532b7a1547153719541324085b784b743b774b542b5b475637575b4a1b491b4b7a487b371b34253653254b774b5b475637575b4b7a46532657143b774b5b47575b471b3b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b731))).map Grid.toRows)
private def box19941_12_gram149_run0 : Option (Grid 12) := box19941_12_gram149_run0Rows.map Grid.ofRows
private theorem box19941_12_gram149_run0_eq : (box19941_12_gram148_left.bind (run row19941Orientation.signs 32 0x619891b78197b98791878196918697858675817561759765876575b4b7a491a48694a9749574976487b371b384536453615395436532b7a1547153719541324085b784b743b774b542b5b475637575b4a1b491b4b7a487b371b34253653254b774b5b475637575b4b7a46532657143b774b5b47575b471b3b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b731)) = box19941_12_gram149_run0 := by decide +kernel

private def box19941_12_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram149_run0.bind (run row19941Orientation.signs 32 0x619891b78197b98791878196918697858675817561759765876575b4b7a491a48694a9749574976487b371b384536453615395436532b7a1547153719541324085b784b743b774b542b5b475637575b4))).map Grid.toRows)
private def box19941_12_gram149_run32 : Option (Grid 12) := box19941_12_gram149_run32Rows.map Grid.ofRows
private theorem box19941_12_gram149_run32_eq : (box19941_12_gram149_run0.bind (run row19941Orientation.signs 32 0x619891b78197b98791878196918697858675817561759765876575b4b7a491a48694a9749574976487b371b384536453615395436532b7a1547153719541324085b784b743b774b542b5b475637575b4)) = box19941_12_gram149_run32 := by decide +kernel

private def box19941_12_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram149_run32.bind (run row19941Orientation.signs 8 0x619891b78197b9879187819691869785))).map Grid.toRows)
private def box19941_12_gram149_run64 : Option (Grid 12) := box19941_12_gram149_run64Rows.map Grid.ofRows
private theorem box19941_12_gram149_run64_eq : (box19941_12_gram149_run32.bind (run row19941Orientation.signs 8 0x619891b78197b9879187819691869785)) = box19941_12_gram149_run64 := by decide +kernel

private theorem box19941_12_gram149_run : box19941_12_gram148_left.bind (run row19941Orientation.signs 72 0x619891b78197b98791878196918697858675817561759765876575b4b7a491a48694a9749574976487b371b384536453615395436532b7a1547153719541324085b784b743b774b542b5b475637575b4a1b491b4b7a487b371b34253653254b774b5b475637575b4b7a46532657143b774b5b47575b471b3b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b731) = box19941_12_gram149_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x619891b78197b98791878196918697858675817561759765876575b4b7a491a48694a9749574976487b371b384536453615395436532b7a1547153719541324085b784b743b774b542b5b475637575b4a1b491b4b7a487b371b34253653254b774b5b475637575b4b7a46532657143b774b5b47575b471b3b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b731 box19941_12_gram149_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x619891b78197b98791878196918697858675817561759765876575b4b7a491a48694a9749574976487b371b384536453615395436532b7a1547153719541324085b784b743b774b542b5b475637575b4 box19941_12_gram149_run32_eq (box19941_12_gram149_run64_eq))

def box19941_12_gram149 : Tree 12 := .close 72 0x619891b78197b98791878196918697858675817561759765876575b4b7a491a48694a9749574976487b371b384536453615395436532b7a1547153719541324085b784b743b774b542b5b475637575b4a1b491b4b7a487b371b34253653254b774b5b475637575b4b7a46532657143b774b5b47575b471b3b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b731
private theorem box19941_12_gram149_checked : box19941_12_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram149_run (by decide +kernel)

private def box19941_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram148_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_12_gram150_run0 : Option (Grid 12) := box19941_12_gram150_run0Rows.map Grid.ofRows
private theorem box19941_12_gram150_run0_eq : (box19941_12_gram148_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731)) = box19941_12_gram150_run0 := by decide +kernel

private theorem box19941_12_gram150_run : box19941_12_gram148_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731) = box19941_12_gram150_run0 :=
  box19941_12_gram150_run0_eq

def box19941_12_gram150 : Tree 12 := .close 8 0xb471b74174ba71baa1b4b7a474b1b731
private theorem box19941_12_gram150_checked : box19941_12_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram148_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram150_run (by decide +kernel)

def box19941_12_gram148 : Tree 12 := .split 0 0x0 1 11 (43329746641927) box19941_12_gram149 box19941_12_gram150
private theorem box19941_12_gram148_checked : box19941_12_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram146_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram148_run box19941_12_gram148_left_eq box19941_12_gram148_right_eq box19941_12_gram149_checked box19941_12_gram150_checked

def box19941_12_gram146 : Tree 12 := .split 2 0x74baa1b4 3 11 (-136392300865727) box19941_12_gram147 box19941_12_gram148
private theorem box19941_12_gram146_checked : box19941_12_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram145_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram146_run box19941_12_gram146_left_eq box19941_12_gram146_right_eq box19941_12_gram147_checked box19941_12_gram148_checked

private def box19941_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram145_right.bind (run row19941Orientation.signs 10 0x708474ba84b954b1b051b941b731a1b491b4b1a4))).map Grid.toRows)
private def box19941_12_gram151_run0 : Option (Grid 12) := box19941_12_gram151_run0Rows.map Grid.ofRows
private theorem box19941_12_gram151_run0_eq : (box19941_12_gram145_right.bind (run row19941Orientation.signs 10 0x708474ba84b954b1b051b941b731a1b491b4b1a4)) = box19941_12_gram151_run0 := by decide +kernel

private theorem box19941_12_gram151_run : box19941_12_gram145_right.bind (run row19941Orientation.signs 10 0x708474ba84b954b1b051b941b731a1b491b4b1a4) = box19941_12_gram151_run0 :=
  box19941_12_gram151_run0_eq

private def box19941_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram151_run0 0 0 3 11 (-136392300865727) false).map Grid.toRows)
private def box19941_12_gram151_left : Option (Grid 12) := box19941_12_gram151_leftRows.map Grid.ofRows
private theorem box19941_12_gram151_left_eq : splitChild? row19941Orientation.signs box19941_12_gram151_run0 0 0 3 11 (-136392300865727) false = box19941_12_gram151_left := by decide +kernel

private def box19941_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram151_run0 0 0 3 11 (-136392300865727) true).map Grid.toRows)
private def box19941_12_gram151_right : Option (Grid 12) := box19941_12_gram151_rightRows.map Grid.ofRows
private theorem box19941_12_gram151_right_eq : splitChild? row19941Orientation.signs box19941_12_gram151_run0 0 0 3 11 (-136392300865727) true = box19941_12_gram151_right := by decide +kernel

private def box19941_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram151_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b0874074ba71ba43b993b887b3b0734253b731))).map Grid.toRows)
private def box19941_12_gram152_run0 : Option (Grid 12) := box19941_12_gram152_run0Rows.map Grid.ofRows
private theorem box19941_12_gram152_run0_eq : (box19941_12_gram151_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b0874074ba71ba43b993b887b3b0734253b731)) = box19941_12_gram152_run0 := by decide +kernel

private theorem box19941_12_gram152_run : box19941_12_gram151_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b0874074ba71ba43b993b887b3b0734253b731) = box19941_12_gram152_run0 :=
  box19941_12_gram152_run0_eq

def box19941_12_gram152 : Tree 12 := .close 18 0x8174817381434372745242717251754184b0874074ba71ba43b993b887b3b0734253b731
private theorem box19941_12_gram152_checked : box19941_12_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram152_run (by decide +kernel)

private def box19941_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram151_right.bind (run row19941Orientation.signs 4 0x708484b087b3b073))).map Grid.toRows)
private def box19941_12_gram153_run0 : Option (Grid 12) := box19941_12_gram153_run0Rows.map Grid.ofRows
private theorem box19941_12_gram153_run0_eq : (box19941_12_gram151_right.bind (run row19941Orientation.signs 4 0x708484b087b3b073)) = box19941_12_gram153_run0 := by decide +kernel

private theorem box19941_12_gram153_run : box19941_12_gram151_right.bind (run row19941Orientation.signs 4 0x708484b087b3b073) = box19941_12_gram153_run0 :=
  box19941_12_gram153_run0_eq

private def box19941_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram153_run0 0 0 4 11 (182923577977626) false).map Grid.toRows)
private def box19941_12_gram153_left : Option (Grid 12) := box19941_12_gram153_leftRows.map Grid.ofRows
private theorem box19941_12_gram153_left_eq : splitChild? row19941Orientation.signs box19941_12_gram153_run0 0 0 4 11 (182923577977626) false = box19941_12_gram153_left := by decide +kernel

private def box19941_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram153_run0 0 0 4 11 (182923577977626) true).map Grid.toRows)
private def box19941_12_gram153_right : Option (Grid 12) := box19941_12_gram153_rightRows.map Grid.ofRows
private theorem box19941_12_gram153_right_eq : splitChild? row19941Orientation.signs box19941_12_gram153_run0 0 0 4 11 (182923577977626) true = box19941_12_gram153_right := by decide +kernel

private def box19941_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram153_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_12_gram154_run0 : Option (Grid 12) := box19941_12_gram154_run0Rows.map Grid.ofRows
private theorem box19941_12_gram154_run0_eq : (box19941_12_gram153_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_12_gram154_run0 := by decide +kernel

private theorem box19941_12_gram154_run : box19941_12_gram153_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_12_gram154_run0 :=
  box19941_12_gram154_run0_eq

def box19941_12_gram154 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_12_gram154_checked : box19941_12_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram154_run (by decide +kernel)

private def box19941_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram153_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_12_gram155_run0 : Option (Grid 12) := box19941_12_gram155_run0Rows.map Grid.ofRows
private theorem box19941_12_gram155_run0_eq : (box19941_12_gram153_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_12_gram155_run0 := by decide +kernel

private theorem box19941_12_gram155_run : box19941_12_gram153_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_12_gram155_run0 :=
  box19941_12_gram155_run0_eq

def box19941_12_gram155 : Tree 12 := .close 1 0xb084
private theorem box19941_12_gram155_checked : box19941_12_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram153_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram155_run (by decide +kernel)

def box19941_12_gram153 : Tree 12 := .split 4 0x708484b087b3b073 4 11 (182923577977626) box19941_12_gram154 box19941_12_gram155
private theorem box19941_12_gram153_checked : box19941_12_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram151_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram153_run box19941_12_gram153_left_eq box19941_12_gram153_right_eq box19941_12_gram154_checked box19941_12_gram155_checked

def box19941_12_gram151 : Tree 12 := .split 10 0x708474ba84b954b1b051b941b731a1b491b4b1a4 3 11 (-136392300865727) box19941_12_gram152 box19941_12_gram153
private theorem box19941_12_gram151_checked : box19941_12_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram145_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram151_run box19941_12_gram151_left_eq box19941_12_gram151_right_eq box19941_12_gram152_checked box19941_12_gram153_checked

def box19941_12_gram145 : Tree 12 := .split 1 0x87b3 4 11 (159657939421676) box19941_12_gram146 box19941_12_gram151
private theorem box19941_12_gram145_checked : box19941_12_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram143_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram145_run box19941_12_gram145_left_eq box19941_12_gram145_right_eq box19941_12_gram146_checked box19941_12_gram151_checked

def box19941_12_gram143 : Tree 12 := .split 2 0x54b1b731 3 11 (-159657939421677) box19941_12_gram144 box19941_12_gram145
private theorem box19941_12_gram143_checked : box19941_12_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram143_run box19941_12_gram143_left_eq box19941_12_gram143_right_eq box19941_12_gram144_checked box19941_12_gram145_checked

private def box19941_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram142_right.bind (run row19941Orientation.signs 4 0x74bab731b031b021))).map Grid.toRows)
private def box19941_12_gram156_run0 : Option (Grid 12) := box19941_12_gram156_run0Rows.map Grid.ofRows
private theorem box19941_12_gram156_run0_eq : (box19941_12_gram142_right.bind (run row19941Orientation.signs 4 0x74bab731b031b021)) = box19941_12_gram156_run0 := by decide +kernel

private theorem box19941_12_gram156_run : box19941_12_gram142_right.bind (run row19941Orientation.signs 4 0x74bab731b031b021) = box19941_12_gram156_run0 :=
  box19941_12_gram156_run0_eq

private def box19941_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram156_run0 0 0 4 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram156_left : Option (Grid 12) := box19941_12_gram156_leftRows.map Grid.ofRows
private theorem box19941_12_gram156_left_eq : splitChild? row19941Orientation.signs box19941_12_gram156_run0 0 0 4 11 (159657939421676) false = box19941_12_gram156_left := by decide +kernel

private def box19941_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram156_run0 0 0 4 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram156_right : Option (Grid 12) := box19941_12_gram156_rightRows.map Grid.ofRows
private theorem box19941_12_gram156_right_eq : splitChild? row19941Orientation.signs box19941_12_gram156_run0 0 0 4 11 (159657939421676) true = box19941_12_gram156_right := by decide +kernel

private def box19941_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram156_left.bind (run row19941Orientation.signs 12 0xb1a7a1b471b4b7a4b174a174b471b74174ba71baa1b4b741))).map Grid.toRows)
private def box19941_12_gram157_run0 : Option (Grid 12) := box19941_12_gram157_run0Rows.map Grid.ofRows
private theorem box19941_12_gram157_run0_eq : (box19941_12_gram156_left.bind (run row19941Orientation.signs 12 0xb1a7a1b471b4b7a4b174a174b471b74174ba71baa1b4b741)) = box19941_12_gram157_run0 := by decide +kernel

private theorem box19941_12_gram157_run : box19941_12_gram156_left.bind (run row19941Orientation.signs 12 0xb1a7a1b471b4b7a4b174a174b471b74174ba71baa1b4b741) = box19941_12_gram157_run0 :=
  box19941_12_gram157_run0_eq

def box19941_12_gram157 : Tree 12 := .close 12 0xb1a7a1b471b4b7a4b174a174b471b74174ba71baa1b4b741
private theorem box19941_12_gram157_checked : box19941_12_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram156_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram157_run (by decide +kernel)

private def box19941_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram156_right.bind (run row19941Orientation.signs 21 0x4073437274b143b142b1b7a1b47142717251b7417541703174ba71bab1a7a1b4b7a4708454b1b74184b0))).map Grid.toRows)
private def box19941_12_gram158_run0 : Option (Grid 12) := box19941_12_gram158_run0Rows.map Grid.ofRows
private theorem box19941_12_gram158_run0_eq : (box19941_12_gram156_right.bind (run row19941Orientation.signs 21 0x4073437274b143b142b1b7a1b47142717251b7417541703174ba71bab1a7a1b4b7a4708454b1b74184b0)) = box19941_12_gram158_run0 := by decide +kernel

private theorem box19941_12_gram158_run : box19941_12_gram156_right.bind (run row19941Orientation.signs 21 0x4073437274b143b142b1b7a1b47142717251b7417541703174ba71bab1a7a1b4b7a4708454b1b74184b0) = box19941_12_gram158_run0 :=
  box19941_12_gram158_run0_eq

def box19941_12_gram158 : Tree 12 := .close 21 0x4073437274b143b142b1b7a1b47142717251b7417541703174ba71bab1a7a1b4b7a4708454b1b74184b0
private theorem box19941_12_gram158_checked : box19941_12_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram156_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram158_run (by decide +kernel)

def box19941_12_gram156 : Tree 12 := .split 4 0x74bab731b031b021 4 11 (159657939421676) box19941_12_gram157 box19941_12_gram158
private theorem box19941_12_gram156_checked : box19941_12_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram142_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram156_run box19941_12_gram156_left_eq box19941_12_gram156_right_eq box19941_12_gram157_checked box19941_12_gram158_checked

def box19941_12_gram142 : Tree 12 := .split 0 0x0 1 11 (66595385197877) box19941_12_gram143 box19941_12_gram156
theorem box19941_12_gram142_checked : box19941_12_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram142_run box19941_12_gram142_left_eq box19941_12_gram142_right_eq box19941_12_gram143_checked box19941_12_gram156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
