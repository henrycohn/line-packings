module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

/-! # Gram checks for row 27773 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram2_left.bind (run row27773Orientation.signs 22 0x9053637276329540a287b26463726352823142314031732143503250a2658271435153215021325021505210))).map Grid.toRows)
private def box27773_14_gram3_run0 : Option (Grid 12) := box27773_14_gram3_run0Rows.map Grid.ofRows
private theorem box27773_14_gram3_run0_eq : (box27773_14_gram2_left.bind (run row27773Orientation.signs 22 0x9053637276329540a287b26463726352823142314031732143503250a2658271435153215021325021505210)) = box27773_14_gram3_run0 := by decide +kernel

private theorem box27773_14_gram3_run : box27773_14_gram2_left.bind (run row27773Orientation.signs 22 0x9053637276329540a287b26463726352823142314031732143503250a2658271435153215021325021505210) = box27773_14_gram3_run0 :=
  box27773_14_gram3_run0_eq

private def box27773_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram3_run0 0 0 0 5 (58651373829431) false).map Grid.toRows)
private def box27773_14_gram3_left : Option (Grid 12) := box27773_14_gram3_leftRows.map Grid.ofRows
private theorem box27773_14_gram3_left_eq : splitChild? row27773Orientation.signs box27773_14_gram3_run0 0 0 0 5 (58651373829431) false = box27773_14_gram3_left := by decide +kernel

private def box27773_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram3_run0 0 0 0 5 (58651373829431) true).map Grid.toRows)
private def box27773_14_gram3_right : Option (Grid 12) := box27773_14_gram3_rightRows.map Grid.ofRows
private theorem box27773_14_gram3_right_eq : splitChild? row27773Orientation.signs box27773_14_gram3_run0 0 0 0 5 (58651373829431) true = box27773_14_gram3_right := by decide +kernel

private def box27773_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram3_left.bind (run row27773Orientation.signs 30 0x20b6b296b2a5b0a5a265b593a0839653925360536372b362b0627652a3526352605275328032a2818271a25182317321532150213250215095405210))).map Grid.toRows)
private def box27773_14_gram4_run0 : Option (Grid 12) := box27773_14_gram4_run0Rows.map Grid.ofRows
private theorem box27773_14_gram4_run0_eq : (box27773_14_gram3_left.bind (run row27773Orientation.signs 30 0x20b6b296b2a5b0a5a265b593a0839653925360536372b362b0627652a3526352605275328032a2818271a25182317321532150213250215095405210)) = box27773_14_gram4_run0 := by decide +kernel

private theorem box27773_14_gram4_run : box27773_14_gram3_left.bind (run row27773Orientation.signs 30 0x20b6b296b2a5b0a5a265b593a0839653925360536372b362b0627652a3526352605275328032a2818271a25182317321532150213250215095405210) = box27773_14_gram4_run0 :=
  box27773_14_gram4_run0_eq

def box27773_14_gram4 : Tree 12 := .close 30 0x20b6b296b2a5b0a5a265b593a0839653925360536372b362b0627652a3526352605275328032a2818271a25182317321532150213250215095405210
private theorem box27773_14_gram4_checked : box27773_14_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram4_run (by decide +kernel)

private def box27773_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram3_right.bind (run row27773Orientation.signs 20 0xa7819150954071549053763275329540b26473549053637275324051423153214350325021509540))).map Grid.toRows)
private def box27773_14_gram5_run0 : Option (Grid 12) := box27773_14_gram5_run0Rows.map Grid.ofRows
private theorem box27773_14_gram5_run0_eq : (box27773_14_gram3_right.bind (run row27773Orientation.signs 20 0xa7819150954071549053763275329540b26473549053637275324051423153214350325021509540)) = box27773_14_gram5_run0 := by decide +kernel

private theorem box27773_14_gram5_run : box27773_14_gram3_right.bind (run row27773Orientation.signs 20 0xa7819150954071549053763275329540b26473549053637275324051423153214350325021509540) = box27773_14_gram5_run0 :=
  box27773_14_gram5_run0_eq

private def box27773_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram5_run0 0 0 1 2 (77649545569458) false).map Grid.toRows)
private def box27773_14_gram5_left : Option (Grid 12) := box27773_14_gram5_leftRows.map Grid.ofRows
private theorem box27773_14_gram5_left_eq : splitChild? row27773Orientation.signs box27773_14_gram5_run0 0 0 1 2 (77649545569458) false = box27773_14_gram5_left := by decide +kernel

private def box27773_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram5_run0 0 0 1 2 (77649545569458) true).map Grid.toRows)
private def box27773_14_gram5_right : Option (Grid 12) := box27773_14_gram5_rightRows.map Grid.ofRows
private theorem box27773_14_gram5_right_eq : splitChild? row27773Orientation.signs box27773_14_gram5_run0 0 0 1 2 (77649545569458) true = box27773_14_gram5_right := by decide +kernel

private def box27773_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram5_left.bind (run row27773Orientation.signs 32 0x40b9b476b0a5a065b574b764b064a083a67390536472607276328032b7a1a7814251b490325021509540b165a165b065735471547054b593b193a673915390536053b362a35263526152605275326132a27143514051532150215210))).map Grid.toRows)
private def box27773_14_gram6_run0 : Option (Grid 12) := box27773_14_gram6_run0Rows.map Grid.ofRows
private theorem box27773_14_gram6_run0_eq : (box27773_14_gram5_left.bind (run row27773Orientation.signs 32 0x40b9b476b0a5a065b574b764b064a083a67390536472607276328032b7a1a7814251b490325021509540b165a165b065735471547054b593b193a673915390536053b362a35263526152605275326132a27143514051532150215210)) = box27773_14_gram6_run0 := by decide +kernel

private def box27773_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram6_run0.bind (run row27773Orientation.signs 14 0x40b9b476b0a5a065b574b764b064a083a67390536472607276328032))).map Grid.toRows)
private def box27773_14_gram6_run32 : Option (Grid 12) := box27773_14_gram6_run32Rows.map Grid.ofRows
private theorem box27773_14_gram6_run32_eq : (box27773_14_gram6_run0.bind (run row27773Orientation.signs 14 0x40b9b476b0a5a065b574b764b064a083a67390536472607276328032)) = box27773_14_gram6_run32 := by decide +kernel

private theorem box27773_14_gram6_run : box27773_14_gram5_left.bind (run row27773Orientation.signs 46 0x40b9b476b0a5a065b574b764b064a083a67390536472607276328032b7a1a7814251b490325021509540b165a165b065735471547054b593b193a673915390536053b362a35263526152605275326132a27143514051532150215210) = box27773_14_gram6_run32 :=
  run_from_eq row27773Orientation.signs 32 14 0x40b9b476b0a5a065b574b764b064a083a67390536472607276328032b7a1a7814251b490325021509540b165a165b065735471547054b593b193a673915390536053b362a35263526152605275326132a27143514051532150215210 box27773_14_gram6_run0_eq (box27773_14_gram6_run32_eq)

def box27773_14_gram6 : Tree 12 := .close 46 0x40b9b476b0a5a065b574b764b064a083a67390536472607276328032b7a1a7814251b490325021509540b165a165b065735471547054b593b193a673915390536053b362a35263526152605275326132a27143514051532150215210
private theorem box27773_14_gram6_checked : box27773_14_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram6_run (by decide +kernel)

private def box27773_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram5_right.bind (run row27773Orientation.signs 3 0x803282715321))).map Grid.toRows)
private def box27773_14_gram7_run0 : Option (Grid 12) := box27773_14_gram7_run0Rows.map Grid.ofRows
private theorem box27773_14_gram7_run0_eq : (box27773_14_gram5_right.bind (run row27773Orientation.signs 3 0x803282715321)) = box27773_14_gram7_run0 := by decide +kernel

private theorem box27773_14_gram7_run : box27773_14_gram5_right.bind (run row27773Orientation.signs 3 0x803282715321) = box27773_14_gram7_run0 :=
  box27773_14_gram7_run0_eq

private def box27773_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram7_run0 0 0 0 5 (67760934194031) false).map Grid.toRows)
private def box27773_14_gram7_left : Option (Grid 12) := box27773_14_gram7_leftRows.map Grid.ofRows
private theorem box27773_14_gram7_left_eq : splitChild? row27773Orientation.signs box27773_14_gram7_run0 0 0 0 5 (67760934194031) false = box27773_14_gram7_left := by decide +kernel

private def box27773_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram7_run0 0 0 0 5 (67760934194031) true).map Grid.toRows)
private def box27773_14_gram7_right : Option (Grid 12) := box27773_14_gram7_rightRows.map Grid.ofRows
private theorem box27773_14_gram7_right_eq : splitChild? row27773Orientation.signs box27773_14_gram7_run0 0 0 0 5 (67760934194031) true = box27773_14_gram7_right := by decide +kernel

private def box27773_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram7_left.bind (run row27773Orientation.signs 32 0xa480a4508450843085baa0b98476b065b893b593a0839853905386726072b362a352b0527632853280328271a95095408530a2b6b2a5a0657054b593a083a673905360536372b362a35263527632753281328032a281405182317321325095405210))).map Grid.toRows)
private def box27773_14_gram8_run0 : Option (Grid 12) := box27773_14_gram8_run0Rows.map Grid.ofRows
private theorem box27773_14_gram8_run0_eq : (box27773_14_gram7_left.bind (run row27773Orientation.signs 32 0xa480a4508450843085baa0b98476b065b893b593a0839853905386726072b362a352b0527632853280328271a95095408530a2b6b2a5a0657054b593a083a673905360536372b362a35263527632753281328032a281405182317321325095405210)) = box27773_14_gram8_run0 := by decide +kernel

private def box27773_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram8_run0.bind (run row27773Orientation.signs 17 0xa480a4508450843085baa0b98476b065b893b593a0839853905386726072b362a352))).map Grid.toRows)
private def box27773_14_gram8_run32 : Option (Grid 12) := box27773_14_gram8_run32Rows.map Grid.ofRows
private theorem box27773_14_gram8_run32_eq : (box27773_14_gram8_run0.bind (run row27773Orientation.signs 17 0xa480a4508450843085baa0b98476b065b893b593a0839853905386726072b362a352)) = box27773_14_gram8_run32 := by decide +kernel

private theorem box27773_14_gram8_run : box27773_14_gram7_left.bind (run row27773Orientation.signs 49 0xa480a4508450843085baa0b98476b065b893b593a0839853905386726072b362a352b0527632853280328271a95095408530a2b6b2a5a0657054b593a083a673905360536372b362a35263527632753281328032a281405182317321325095405210) = box27773_14_gram8_run32 :=
  run_from_eq row27773Orientation.signs 32 17 0xa480a4508450843085baa0b98476b065b893b593a0839853905386726072b362a352b0527632853280328271a95095408530a2b6b2a5a0657054b593a083a673905360536372b362a35263527632753281328032a281405182317321325095405210 box27773_14_gram8_run0_eq (box27773_14_gram8_run32_eq)

def box27773_14_gram8 : Tree 12 := .close 49 0xa480a4508450843085baa0b98476b065b893b593a0839853905386726072b362a352b0527632853280328271a95095408530a2b6b2a5a0657054b593a083a673905360536372b362a35263527632753281328032a281405182317321325095405210
private theorem box27773_14_gram8_checked : box27773_14_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram8_run (by decide +kernel)

private def box27773_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram7_right.bind (run row27773Orientation.signs 32 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084b864b764b064b593a083a352b052b490a9508430a2b6b8a586a5b2a5b365b064b593a0839053a352b0528532a671a2718271b490a2b6b2a5b365a065b064b5938032a781a671b4909540b365b065b593865390536072b36571547054b5936372b362635260527632753281326132a28140518231732143503250954085305310))).map Grid.toRows)
private def box27773_14_gram9_run0 : Option (Grid 12) := box27773_14_gram9_run0Rows.map Grid.ofRows
private theorem box27773_14_gram9_run0_eq : (box27773_14_gram7_right.bind (run row27773Orientation.signs 32 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084b864b764b064b593a083a352b052b490a9508430a2b6b8a586a5b2a5b365b064b593a0839053a352b0528532a671a2718271b490a2b6b2a5b365a065b064b5938032a781a671b4909540b365b065b593865390536072b36571547054b5936372b362635260527632753281326132a28140518231732143503250954085305310)) = box27773_14_gram9_run0 := by decide +kernel

private def box27773_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram9_run0.bind (run row27773Orientation.signs 32 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084b864b764b064b593a083a352b052b490a9508430a2b6b8a586a5b2a5b365b064b593a0839053a352b0528532a671a2718271b490a2b6b2a5b365a065b064b593))).map Grid.toRows)
private def box27773_14_gram9_run32 : Option (Grid 12) := box27773_14_gram9_run32Rows.map Grid.ofRows
private theorem box27773_14_gram9_run32_eq : (box27773_14_gram9_run0.bind (run row27773Orientation.signs 32 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084b864b764b064b593a083a352b052b490a9508430a2b6b8a586a5b2a5b365b064b593a0839053a352b0528532a671a2718271b490a2b6b2a5b365a065b064b593)) = box27773_14_gram9_run32 := by decide +kernel

private def box27773_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram9_run32.bind (run row27773Orientation.signs 13 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084))).map Grid.toRows)
private def box27773_14_gram9_run64 : Option (Grid 12) := box27773_14_gram9_run64Rows.map Grid.ofRows
private theorem box27773_14_gram9_run64_eq : (box27773_14_gram9_run32.bind (run row27773Orientation.signs 13 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084)) = box27773_14_gram9_run64 := by decide +kernel

private theorem box27773_14_gram9_run : box27773_14_gram7_right.bind (run row27773Orientation.signs 77 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084b864b764b064b593a083a352b052b490a9508430a2b6b8a586a5b2a5b365b064b593a0839053a352b0528532a671a2718271b490a2b6b2a5b365a065b064b5938032a781a671b4909540b365b065b593865390536072b36571547054b5936372b362635260527632753281326132a28140518231732143503250954085305310) = box27773_14_gram9_run64 :=
  run_from_eq row27773Orientation.signs 32 45 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084b864b764b064b593a083a352b052b490a9508430a2b6b8a586a5b2a5b365b064b593a0839053a352b0528532a671a2718271b490a2b6b2a5b365a065b064b5938032a781a671b4909540b365b065b593865390536072b36571547054b5936372b362635260527632753281326132a28140518231732143503250954085305310 box27773_14_gram9_run0_eq (run_from_eq row27773Orientation.signs 32 13 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084b864b764b064b593a083a352b052b490a9508430a2b6b8a586a5b2a5b365b064b593a0839053a352b0528532a671a2718271b490a2b6b2a5b365a065b064b593 box27773_14_gram9_run32_eq (box27773_14_gram9_run64_eq))

def box27773_14_gram9 : Tree 12 := .close 77 0x98a598a39853a352a9b0a9509540a0b9a2b6b276b2a5b0a5b084b864b764b064b593a083a352b052b490a9508430a2b6b8a586a5b2a5b365b064b593a0839053a352b0528532a671a2718271b490a2b6b2a5b365a065b064b5938032a781a671b4909540b365b065b593865390536072b36571547054b5936372b362635260527632753281326132a28140518231732143503250954085305310
private theorem box27773_14_gram9_checked : box27773_14_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram9_run (by decide +kernel)

def box27773_14_gram7 : Tree 12 := .split 3 0x803282715321 0 5 (67760934194031) box27773_14_gram8 box27773_14_gram9
private theorem box27773_14_gram7_checked : box27773_14_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram7_run box27773_14_gram7_left_eq box27773_14_gram7_right_eq box27773_14_gram8_checked box27773_14_gram9_checked

def box27773_14_gram5 : Tree 12 := .split 20 0xa7819150954071549053763275329540b26473549053637275324051423153214350325021509540 1 2 (77649545569458) box27773_14_gram6 box27773_14_gram7
private theorem box27773_14_gram5_checked : box27773_14_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram5_run box27773_14_gram5_left_eq box27773_14_gram5_right_eq box27773_14_gram6_checked box27773_14_gram7_checked

def box27773_14_gram3 : Tree 12 := .split 22 0x9053637276329540a287b26463726352823142314031732143503250a2658271435153215021325021505210 0 5 (58651373829431) box27773_14_gram4 box27773_14_gram5
theorem box27773_14_gram3_checked : box27773_14_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram3_run box27773_14_gram3_left_eq box27773_14_gram3_right_eq box27773_14_gram4_checked box27773_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
