module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11384 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11384_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11384Pattern row11384Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11384_7_start : Option (Grid 12) := box11384_7_startRows.map Grid.ofRows
private theorem box11384_7_start_eq : (some (angleStart row11384Pattern row11384Cuts (206373934487043, 206743370393976))) = box11384_7_start := by decide +kernel

private def box11384_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_7_start.bind (run row11384Orientation.signs 32 0x2130a376a276327664b376324031b49843983276b384b49342539843607250727632708164b853b8b498b398439892a7327698438143763243983276984376324381))).map Grid.toRows)
private def box11384_7_gram0_run0 : Option (Grid 12) := box11384_7_gram0_run0Rows.map Grid.ofRows
private theorem box11384_7_gram0_run0_eq : (box11384_7_start.bind (run row11384Orientation.signs 32 0x2130a376a276327664b376324031b49843983276b384b49342539843607250727632708164b853b8b498b398439892a7327698438143763243983276984376324381)) = box11384_7_gram0_run0 := by decide +kernel

private def box11384_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_7_gram0_run0.bind (run row11384Orientation.signs 1 0x2130))).map Grid.toRows)
private def box11384_7_gram0_run32 : Option (Grid 12) := box11384_7_gram0_run32Rows.map Grid.ofRows
private theorem box11384_7_gram0_run32_eq : (box11384_7_gram0_run0.bind (run row11384Orientation.signs 1 0x2130)) = box11384_7_gram0_run32 := by decide +kernel

private theorem box11384_7_gram0_run : box11384_7_start.bind (run row11384Orientation.signs 33 0x2130a376a276327664b376324031b49843983276b384b49342539843607250727632708164b853b8b498b398439892a7327698438143763243983276984376324381) = box11384_7_gram0_run32 :=
  run_from_eq row11384Orientation.signs 32 1 0x2130a376a276327664b376324031b49843983276b384b49342539843607250727632708164b853b8b498b398439892a7327698438143763243983276984376324381 box11384_7_gram0_run0_eq (box11384_7_gram0_run32_eq)

private def box11384_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_7_gram0_run32 0 0 0 5 (108637737219519) false).map Grid.toRows)
private def box11384_7_gram0_left : Option (Grid 12) := box11384_7_gram0_leftRows.map Grid.ofRows
private theorem box11384_7_gram0_left_eq : splitChild? row11384Orientation.signs box11384_7_gram0_run32 0 0 0 5 (108637737219519) false = box11384_7_gram0_left := by decide +kernel

private def box11384_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_7_gram0_run32 0 0 0 5 (108637737219519) true).map Grid.toRows)
private def box11384_7_gram0_right : Option (Grid 12) := box11384_7_gram0_rightRows.map Grid.ofRows
private theorem box11384_7_gram0_right_eq : splitChild? row11384Orientation.signs box11384_7_gram0_run32 0 0 0 5 (108637737219519) true = box11384_7_gram0_right := by decide +kernel

private theorem box11384_7_gram1_run : box11384_7_gram0_left.bind (run row11384Orientation.signs 0 0x0) = box11384_7_gram0_left :=
  run_from_zero row11384Orientation.signs 0 box11384_7_gram0_left

private def box11384_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_7_gram0_left 0 0 3 5 (-122948311041569) false).map Grid.toRows)
private def box11384_7_gram1_left : Option (Grid 12) := box11384_7_gram1_leftRows.map Grid.ofRows
private theorem box11384_7_gram1_left_eq : splitChild? row11384Orientation.signs box11384_7_gram0_left 0 0 3 5 (-122948311041569) false = box11384_7_gram1_left := by decide +kernel

private def box11384_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_7_gram0_left 0 0 3 5 (-122948311041569) true).map Grid.toRows)
private def box11384_7_gram1_right : Option (Grid 12) := box11384_7_gram1_rightRows.map Grid.ofRows
private theorem box11384_7_gram1_right_eq : splitChild? row11384Orientation.signs box11384_7_gram0_left 0 0 3 5 (-122948311041569) true = box11384_7_gram1_right := by decide +kernel

private def box11384_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_7_gram1_left.bind (run row11384Orientation.signs 25 0x926464939263964392436432324121304320421096bab643a932643232414031213043203210925442532153954364526532))).map Grid.toRows)
private def box11384_7_gram2_run0 : Option (Grid 12) := box11384_7_gram2_run0Rows.map Grid.ofRows
private theorem box11384_7_gram2_run0_eq : (box11384_7_gram1_left.bind (run row11384Orientation.signs 25 0x926464939263964392436432324121304320421096bab643a932643232414031213043203210925442532153954364526532)) = box11384_7_gram2_run0 := by decide +kernel

private theorem box11384_7_gram2_run : box11384_7_gram1_left.bind (run row11384Orientation.signs 25 0x926464939263964392436432324121304320421096bab643a932643232414031213043203210925442532153954364526532) = box11384_7_gram2_run0 :=
  box11384_7_gram2_run0_eq

def box11384_7_gram2 : Tree 12 := .close 25 0x926464939263964392436432324121304320421096bab643a932643232414031213043203210925442532153954364526532
private theorem box11384_7_gram2_checked : box11384_7_gram2.checkToFrom row11384Orientation.signs (fun _ => false) box11384_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11384_7_gram2_run (by decide +kernel)

private def box11384_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_7_gram1_right.bind (run row11384Orientation.signs 32 0x312021988296928691869876968492546493829342939563914381436452615276328271324121404320421096ba42978796928698765194925465b3429361839563a95391728271403196ba53b8b39843984297879692869876925465b39563a95396ba7498a987b68796878276b385a3759583957365738753))).map Grid.toRows)
private def box11384_7_gram3_run0 : Option (Grid 12) := box11384_7_gram3_run0Rows.map Grid.ofRows
private theorem box11384_7_gram3_run0_eq : (box11384_7_gram1_right.bind (run row11384Orientation.signs 32 0x312021988296928691869876968492546493829342939563914381436452615276328271324121404320421096ba42978796928698765194925465b3429361839563a95391728271403196ba53b8b39843984297879692869876925465b39563a95396ba7498a987b68796878276b385a3759583957365738753)) = box11384_7_gram3_run0 := by decide +kernel

private def box11384_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_7_gram3_run0.bind (run row11384Orientation.signs 29 0x312021988296928691869876968492546493829342939563914381436452615276328271324121404320421096ba429787969286987651949254))).map Grid.toRows)
private def box11384_7_gram3_run32 : Option (Grid 12) := box11384_7_gram3_run32Rows.map Grid.ofRows
private theorem box11384_7_gram3_run32_eq : (box11384_7_gram3_run0.bind (run row11384Orientation.signs 29 0x312021988296928691869876968492546493829342939563914381436452615276328271324121404320421096ba429787969286987651949254)) = box11384_7_gram3_run32 := by decide +kernel

private theorem box11384_7_gram3_run : box11384_7_gram1_right.bind (run row11384Orientation.signs 61 0x312021988296928691869876968492546493829342939563914381436452615276328271324121404320421096ba42978796928698765194925465b3429361839563a95391728271403196ba53b8b39843984297879692869876925465b39563a95396ba7498a987b68796878276b385a3759583957365738753) = box11384_7_gram3_run32 :=
  run_from_eq row11384Orientation.signs 32 29 0x312021988296928691869876968492546493829342939563914381436452615276328271324121404320421096ba42978796928698765194925465b3429361839563a95391728271403196ba53b8b39843984297879692869876925465b39563a95396ba7498a987b68796878276b385a3759583957365738753 box11384_7_gram3_run0_eq (box11384_7_gram3_run32_eq)

def box11384_7_gram3 : Tree 12 := .close 61 0x312021988296928691869876968492546493829342939563914381436452615276328271324121404320421096ba42978796928698765194925465b3429361839563a95391728271403196ba53b8b39843984297879692869876925465b39563a95396ba7498a987b68796878276b385a3759583957365738753
private theorem box11384_7_gram3_checked : box11384_7_gram3.checkToFrom row11384Orientation.signs (fun _ => false) box11384_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11384_7_gram3_run (by decide +kernel)

def box11384_7_gram1 : Tree 12 := .split 0 0x0 3 5 (-122948311041569) box11384_7_gram2 box11384_7_gram3
private theorem box11384_7_gram1_checked : box11384_7_gram1.checkToFrom row11384Orientation.signs (fun _ => false) box11384_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11384_7_gram1_run box11384_7_gram1_left_eq box11384_7_gram1_right_eq box11384_7_gram2_checked box11384_7_gram3_checked

private def box11384_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_7_gram0_right.bind (run row11384Orientation.signs 7 0x6430431040634053645260526580))).map Grid.toRows)
private def box11384_7_gram4_run0 : Option (Grid 12) := box11384_7_gram4_run0Rows.map Grid.ofRows
private theorem box11384_7_gram4_run0_eq : (box11384_7_gram0_right.bind (run row11384Orientation.signs 7 0x6430431040634053645260526580)) = box11384_7_gram4_run0 := by decide +kernel

private theorem box11384_7_gram4_run : box11384_7_gram0_right.bind (run row11384Orientation.signs 7 0x6430431040634053645260526580) = box11384_7_gram4_run0 :=
  box11384_7_gram4_run0_eq

def box11384_7_gram4 : Tree 12 := .close 7 0x6430431040634053645260526580
private theorem box11384_7_gram4_checked : box11384_7_gram4.checkToFrom row11384Orientation.signs (fun _ => false) box11384_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11384_7_gram4_run (by decide +kernel)

def box11384_7_gram0 : Tree 12 := .split 33 0x2130a376a276327664b376324031b49843983276b384b49342539843607250727632708164b853b8b498b398439892a7327698438143763243983276984376324381 0 5 (108637737219519) box11384_7_gram1 box11384_7_gram4
private theorem box11384_7_gram0_checked : box11384_7_gram0.checkToFrom row11384Orientation.signs (fun _ => false) box11384_7_start = true :=
  Tree.checkToFrom_split_eq box11384_7_gram0_run box11384_7_gram0_left_eq box11384_7_gram0_right_eq box11384_7_gram1_checked box11384_7_gram4_checked

def box11384_7 : CoherenceTree 12 := .box box11384_7_gram0

theorem box11384_7_checked : box11384_7.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11384Pattern) (s := row11384Orientation.signs) (cuts := row11384Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11384_7_gram0)
    box11384_7_start_eq box11384_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
