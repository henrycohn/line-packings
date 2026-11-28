module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11384 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11384_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11384Pattern row11384Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11384_6_start : Option (Grid 12) := box11384_6_startRows.map Grid.ofRows
private theorem box11384_6_start_eq : (some (angleStart row11384Pattern row11384Cuts (206004498580110, 206373934487043))) = box11384_6_start := by decide +kernel

private def box11384_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_6_start.bind (run row11384Orientation.signs 29 0x70814031213053b8b398a376a27632764253984381436072763243983276b2a5984376323276763264b853b8b398439832769843763243813270))).map Grid.toRows)
private def box11384_6_gram0_run0 : Option (Grid 12) := box11384_6_gram0_run0Rows.map Grid.ofRows
private theorem box11384_6_gram0_run0_eq : (box11384_6_start.bind (run row11384Orientation.signs 29 0x70814031213053b8b398a376a27632764253984381436072763243983276b2a5984376323276763264b853b8b398439832769843763243813270)) = box11384_6_gram0_run0 := by decide +kernel

private theorem box11384_6_gram0_run : box11384_6_start.bind (run row11384Orientation.signs 29 0x70814031213053b8b398a376a27632764253984381436072763243983276b2a5984376323276763264b853b8b398439832769843763243813270) = box11384_6_gram0_run0 :=
  box11384_6_gram0_run0_eq

private def box11384_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_6_gram0_run0 0 0 0 5 (109175974367952) false).map Grid.toRows)
private def box11384_6_gram0_left : Option (Grid 12) := box11384_6_gram0_leftRows.map Grid.ofRows
private theorem box11384_6_gram0_left_eq : splitChild? row11384Orientation.signs box11384_6_gram0_run0 0 0 0 5 (109175974367952) false = box11384_6_gram0_left := by decide +kernel

private def box11384_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_6_gram0_run0 0 0 0 5 (109175974367952) true).map Grid.toRows)
private def box11384_6_gram0_right : Option (Grid 12) := box11384_6_gram0_rightRows.map Grid.ofRows
private theorem box11384_6_gram0_right_eq : splitChild? row11384Orientation.signs box11384_6_gram0_run0 0 0 0 5 (109175974367952) true = box11384_6_gram0_right := by decide +kernel

private theorem box11384_6_gram1_run : box11384_6_gram0_left.bind (run row11384Orientation.signs 0 0x0) = box11384_6_gram0_left :=
  run_from_zero row11384Orientation.signs 0 box11384_6_gram0_left

private def box11384_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_6_gram0_left 0 0 3 5 (-122878122679203) false).map Grid.toRows)
private def box11384_6_gram1_left : Option (Grid 12) := box11384_6_gram1_leftRows.map Grid.ofRows
private theorem box11384_6_gram1_left_eq : splitChild? row11384Orientation.signs box11384_6_gram0_left 0 0 3 5 (-122878122679203) false = box11384_6_gram1_left := by decide +kernel

private def box11384_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_6_gram0_left 0 0 3 5 (-122878122679203) true).map Grid.toRows)
private def box11384_6_gram1_right : Option (Grid 12) := box11384_6_gram1_rightRows.map Grid.ofRows
private theorem box11384_6_gram1_right_eq : splitChild? row11384Orientation.signs box11384_6_gram0_left 0 0 3 5 (-122878122679203) true = box11384_6_gram1_right := by decide +kernel

private def box11384_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_6_gram1_left.bind (run row11384Orientation.signs 32 0x9862963282912140213096ba92baa2b9b2a6a27692a3a29381639843b643b243924391438143a9327632643291326132324140312140213043204210b4989843924332414031402121304320321092a792544253215395436452615265325132))).map Grid.toRows)
private def box11384_6_gram2_run0 : Option (Grid 12) := box11384_6_gram2_run0Rows.map Grid.ofRows
private theorem box11384_6_gram2_run0_eq : (box11384_6_gram1_left.bind (run row11384Orientation.signs 32 0x9862963282912140213096ba92baa2b9b2a6a27692a3a29381639843b643b243924391438143a9327632643291326132324140312140213043204210b4989843924332414031402121304320321092a792544253215395436452615265325132)) = box11384_6_gram2_run0 := by decide +kernel

private def box11384_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_6_gram2_run0.bind (run row11384Orientation.signs 16 0x9862963282912140213096ba92baa2b9b2a6a27692a3a29381639843b643b243))).map Grid.toRows)
private def box11384_6_gram2_run32 : Option (Grid 12) := box11384_6_gram2_run32Rows.map Grid.ofRows
private theorem box11384_6_gram2_run32_eq : (box11384_6_gram2_run0.bind (run row11384Orientation.signs 16 0x9862963282912140213096ba92baa2b9b2a6a27692a3a29381639843b643b243)) = box11384_6_gram2_run32 := by decide +kernel

private theorem box11384_6_gram2_run : box11384_6_gram1_left.bind (run row11384Orientation.signs 48 0x9862963282912140213096ba92baa2b9b2a6a27692a3a29381639843b643b243924391438143a9327632643291326132324140312140213043204210b4989843924332414031402121304320321092a792544253215395436452615265325132) = box11384_6_gram2_run32 :=
  run_from_eq row11384Orientation.signs 32 16 0x9862963282912140213096ba92baa2b9b2a6a27692a3a29381639843b643b243924391438143a9327632643291326132324140312140213043204210b4989843924332414031402121304320321092a792544253215395436452615265325132 box11384_6_gram2_run0_eq (box11384_6_gram2_run32_eq)

def box11384_6_gram2 : Tree 12 := .close 48 0x9862963282912140213096ba92baa2b9b2a6a27692a3a29381639843b643b243924391438143a9327632643291326132324140312140213043204210b4989843924332414031402121304320321092a792544253215395436452615265325132
private theorem box11384_6_gram2_checked : box11384_6_gram2.checkToFrom row11384Orientation.signs (fun _ => false) box11384_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box11384_6_gram2_run (by decide +kernel)

private def box11384_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_6_gram1_right.bind (run row11384Orientation.signs 32 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a932763270326032708132414031214021304320421042979286987651949254649342939563917276328271324140314320421096ba42979687928642869876925465b36493829395637463a9538753425381438271403153b8b39843988796928698766493645296ba65b3a953749892a7b68796878276b385a3759583957365738753))).map Grid.toRows)
private def box11384_6_gram3_run0 : Option (Grid 12) := box11384_6_gram3_run0Rows.map Grid.ofRows
private theorem box11384_6_gram3_run0_eq : (box11384_6_gram1_right.bind (run row11384Orientation.signs 32 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a932763270326032708132414031214021304320421042979286987651949254649342939563917276328271324140314320421096ba42979687928642869876925465b36493829395637463a9538753425381438271403153b8b39843988796928698766493645296ba65b3a953749892a7b68796878276b385a3759583957365738753)) = box11384_6_gram3_run0 := by decide +kernel

private def box11384_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_6_gram3_run0.bind (run row11384Orientation.signs 32 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a932763270326032708132414031214021304320421042979286987651949254649342939563917276328271324140314320421096ba42979687928642869876925465b3))).map Grid.toRows)
private def box11384_6_gram3_run32 : Option (Grid 12) := box11384_6_gram3_run32Rows.map Grid.ofRows
private theorem box11384_6_gram3_run32_eq : (box11384_6_gram3_run0.bind (run row11384Orientation.signs 32 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a932763270326032708132414031214021304320421042979286987651949254649342939563917276328271324140314320421096ba42979687928642869876925465b3)) = box11384_6_gram3_run32 := by decide +kernel

private def box11384_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_6_gram3_run32.bind (run row11384Orientation.signs 26 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a9327632))).map Grid.toRows)
private def box11384_6_gram3_run64 : Option (Grid 12) := box11384_6_gram3_run64Rows.map Grid.ofRows
private theorem box11384_6_gram3_run64_eq : (box11384_6_gram3_run32.bind (run row11384Orientation.signs 26 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a9327632)) = box11384_6_gram3_run64 := by decide +kernel

private theorem box11384_6_gram3_run : box11384_6_gram1_right.bind (run row11384Orientation.signs 90 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a932763270326032708132414031214021304320421042979286987651949254649342939563917276328271324140314320421096ba42979687928642869876925465b36493829395637463a9538753425381438271403153b8b39843988796928698766493645296ba65b3a953749892a7b68796878276b385a3759583957365738753) = box11384_6_gram3_run64 :=
  run_from_eq row11384Orientation.signs 32 58 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a932763270326032708132414031214021304320421042979286987651949254649342939563917276328271324140314320421096ba42979687928642869876925465b36493829395637463a9538753425381438271403153b8b39843988796928698766493645296ba65b3a953749892a7b68796878276b385a3759583957365738753 box11384_6_gram3_run0_eq (run_from_eq row11384Orientation.signs 32 26 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a932763270326032708132414031214021304320421042979286987651949254649342939563917276328271324140314320421096ba42979687928642869876925465b3 box11384_6_gram3_run32_eq (box11384_6_gram3_run64_eq))

def box11384_6_gram3 : Tree 12 := .close 90 0x9864649396436432986143613241617021304320421096ba619881969186987681936183914381436043967264526152a932763270326032708132414031214021304320421042979286987651949254649342939563917276328271324140314320421096ba42979687928642869876925465b36493829395637463a9538753425381438271403153b8b39843988796928698766493645296ba65b3a953749892a7b68796878276b385a3759583957365738753
private theorem box11384_6_gram3_checked : box11384_6_gram3.checkToFrom row11384Orientation.signs (fun _ => false) box11384_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11384_6_gram3_run (by decide +kernel)

def box11384_6_gram1 : Tree 12 := .split 0 0x0 3 5 (-122878122679203) box11384_6_gram2 box11384_6_gram3
private theorem box11384_6_gram1_checked : box11384_6_gram1.checkToFrom row11384Orientation.signs (fun _ => false) box11384_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11384_6_gram1_run box11384_6_gram1_left_eq box11384_6_gram1_right_eq box11384_6_gram2_checked box11384_6_gram3_checked

private def box11384_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_6_gram0_right.bind (run row11384Orientation.signs 20 0x986096ba90a7a987b687968770b5b785b085a07590845084905495a34053a0626052658087505310))).map Grid.toRows)
private def box11384_6_gram4_run0 : Option (Grid 12) := box11384_6_gram4_run0Rows.map Grid.ofRows
private theorem box11384_6_gram4_run0_eq : (box11384_6_gram0_right.bind (run row11384Orientation.signs 20 0x986096ba90a7a987b687968770b5b785b085a07590845084905495a34053a0626052658087505310)) = box11384_6_gram4_run0 := by decide +kernel

private theorem box11384_6_gram4_run : box11384_6_gram0_right.bind (run row11384Orientation.signs 20 0x986096ba90a7a987b687968770b5b785b085a07590845084905495a34053a0626052658087505310) = box11384_6_gram4_run0 :=
  box11384_6_gram4_run0_eq

def box11384_6_gram4 : Tree 12 := .close 20 0x986096ba90a7a987b687968770b5b785b085a07590845084905495a34053a0626052658087505310
private theorem box11384_6_gram4_checked : box11384_6_gram4.checkToFrom row11384Orientation.signs (fun _ => false) box11384_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11384_6_gram4_run (by decide +kernel)

def box11384_6_gram0 : Tree 12 := .split 29 0x70814031213053b8b398a376a27632764253984381436072763243983276b2a5984376323276763264b853b8b398439832769843763243813270 0 5 (109175974367952) box11384_6_gram1 box11384_6_gram4
private theorem box11384_6_gram0_checked : box11384_6_gram0.checkToFrom row11384Orientation.signs (fun _ => false) box11384_6_start = true :=
  Tree.checkToFrom_split_eq box11384_6_gram0_run box11384_6_gram0_left_eq box11384_6_gram0_right_eq box11384_6_gram1_checked box11384_6_gram4_checked

def box11384_6 : CoherenceTree 12 := .box box11384_6_gram0

theorem box11384_6_checked : box11384_6.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11384Pattern) (s := row11384Orientation.signs) (cuts := row11384Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11384_6_gram0)
    box11384_6_start_eq box11384_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
