module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27489_11_start : Option (Grid 12) := box27489_11_startRows.map Grid.ofRows
private theorem box27489_11_start_eq : (some (angleStart row27489Pattern row27489Cuts (207851678114774, 208221114021707))) = box27489_11_start := by decide +kernel

private def box27489_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_start.bind (run row27489Orientation.signs 1 0x7094))).map Grid.toRows)
private def box27489_11_gram0_run0 : Option (Grid 12) := box27489_11_gram0_run0Rows.map Grid.ofRows
private theorem box27489_11_gram0_run0_eq : (box27489_11_start.bind (run row27489Orientation.signs 1 0x7094)) = box27489_11_gram0_run0 := by decide +kernel

private theorem box27489_11_gram0_run : box27489_11_start.bind (run row27489Orientation.signs 1 0x7094) = box27489_11_gram0_run0 :=
  box27489_11_gram0_run0_eq

private def box27489_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram0_run0 0 0 1 7 (-115061786442855) false).map Grid.toRows)
private def box27489_11_gram0_left : Option (Grid 12) := box27489_11_gram0_leftRows.map Grid.ofRows
private theorem box27489_11_gram0_left_eq : splitChild? row27489Orientation.signs box27489_11_gram0_run0 0 0 1 7 (-115061786442855) false = box27489_11_gram0_left := by decide +kernel

private def box27489_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram0_run0 0 0 1 7 (-115061786442855) true).map Grid.toRows)
private def box27489_11_gram0_right : Option (Grid 12) := box27489_11_gram0_rightRows.map Grid.ofRows
private theorem box27489_11_gram0_right_eq : splitChild? row27489Orientation.signs box27489_11_gram0_run0 0 0 1 7 (-115061786442855) true = box27489_11_gram0_right := by decide +kernel

private def box27489_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram0_left.bind (run row27489Orientation.signs 15 0x32102130321021303210a175617471302130a287a7818271327170417621))).map Grid.toRows)
private def box27489_11_gram1_run0 : Option (Grid 12) := box27489_11_gram1_run0Rows.map Grid.ofRows
private theorem box27489_11_gram1_run0_eq : (box27489_11_gram0_left.bind (run row27489Orientation.signs 15 0x32102130321021303210a175617471302130a287a7818271327170417621)) = box27489_11_gram1_run0 := by decide +kernel

private theorem box27489_11_gram1_run : box27489_11_gram0_left.bind (run row27489Orientation.signs 15 0x32102130321021303210a175617471302130a287a7818271327170417621) = box27489_11_gram1_run0 :=
  box27489_11_gram1_run0_eq

private def box27489_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram1_run0 0 0 0 7 (82258009146447) false).map Grid.toRows)
private def box27489_11_gram1_left : Option (Grid 12) := box27489_11_gram1_leftRows.map Grid.ofRows
private theorem box27489_11_gram1_left_eq : splitChild? row27489Orientation.signs box27489_11_gram1_run0 0 0 0 7 (82258009146447) false = box27489_11_gram1_left := by decide +kernel

private def box27489_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram1_run0 0 0 0 7 (82258009146447) true).map Grid.toRows)
private def box27489_11_gram1_right : Option (Grid 12) := box27489_11_gram1_rightRows.map Grid.ofRows
private theorem box27489_11_gram1_right_eq : splitChild? row27489Orientation.signs box27489_11_gram1_run0 0 0 0 7 (82258009146447) true = box27489_11_gram1_right := by decide +kernel

private def box27489_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130))).map Grid.toRows)
private def box27489_11_gram2_run0 : Option (Grid 12) := box27489_11_gram2_run0Rows.map Grid.ofRows
private theorem box27489_11_gram2_run0_eq : (box27489_11_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130)) = box27489_11_gram2_run0 := by decide +kernel

private theorem box27489_11_gram2_run : box27489_11_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130) = box27489_11_gram2_run0 :=
  box27489_11_gram2_run0_eq

private def box27489_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram2_run0 0 0 0 7 (53876989775772) false).map Grid.toRows)
private def box27489_11_gram2_left : Option (Grid 12) := box27489_11_gram2_leftRows.map Grid.ofRows
private theorem box27489_11_gram2_left_eq : splitChild? row27489Orientation.signs box27489_11_gram2_run0 0 0 0 7 (53876989775772) false = box27489_11_gram2_left := by decide +kernel

private def box27489_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram2_run0 0 0 0 7 (53876989775772) true).map Grid.toRows)
private def box27489_11_gram2_right : Option (Grid 12) := box27489_11_gram2_rightRows.map Grid.ofRows
private theorem box27489_11_gram2_right_eq : splitChild? row27489Orientation.signs box27489_11_gram2_run0 0 0 0 7 (53876989775772) true = box27489_11_gram2_right := by decide +kernel

private def box27489_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram2_left.bind (run row27489Orientation.signs 32 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321532195707350974021303210a6b9a9b663959265957392735273907396537053a952a2814031a621652163215321602150219570735043509740213032106395437592649573927352739073507396539253a2814251423165216321502154705370437073502130732063203210532160215021213095735073927032707320))).map Grid.toRows)
private def box27489_11_gram3_run0 : Option (Grid 12) := box27489_11_gram3_run0Rows.map Grid.ofRows
private theorem box27489_11_gram3_run0_eq : (box27489_11_gram2_left.bind (run row27489Orientation.signs 32 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321532195707350974021303210a6b9a9b663959265957392735273907396537053a952a2814031a621652163215321602150219570735043509740213032106395437592649573927352739073507396539253a2814251423165216321502154705370437073502130732063203210532160215021213095735073927032707320)) = box27489_11_gram3_run0 := by decide +kernel

private def box27489_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram3_run0.bind (run row27489Orientation.signs 32 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321532195707350974021303210a6b9a9b663959265957392735273907396537053a952a2814031a621652163215321602150219570735043509740213032106395))).map Grid.toRows)
private def box27489_11_gram3_run32 : Option (Grid 12) := box27489_11_gram3_run32Rows.map Grid.ofRows
private theorem box27489_11_gram3_run32_eq : (box27489_11_gram3_run0.bind (run row27489Orientation.signs 32 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321532195707350974021303210a6b9a9b663959265957392735273907396537053a952a2814031a621652163215321602150219570735043509740213032106395)) = box27489_11_gram3_run32 := by decide +kernel

private def box27489_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram3_run32.bind (run row27489Orientation.signs 20 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321))).map Grid.toRows)
private def box27489_11_gram3_run64 : Option (Grid 12) := box27489_11_gram3_run64Rows.map Grid.ofRows
private theorem box27489_11_gram3_run64_eq : (box27489_11_gram3_run32.bind (run row27489Orientation.signs 20 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321)) = box27489_11_gram3_run64 := by decide +kernel

private theorem box27489_11_gram3_run : box27489_11_gram2_left.bind (run row27489Orientation.signs 84 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321532195707350974021303210a6b9a9b663959265957392735273907396537053a952a2814031a621652163215321602150219570735043509740213032106395437592649573927352739073507396539253a2814251423165216321502154705370437073502130732063203210532160215021213095735073927032707320) = box27489_11_gram3_run64 :=
  run_from_eq row27489Orientation.signs 32 52 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321532195707350974021303210a6b9a9b663959265957392735273907396537053a952a2814031a621652163215321602150219570735043509740213032106395437592649573927352739073507396539253a2814251423165216321502154705370437073502130732063203210532160215021213095735073927032707320 box27489_11_gram3_run0_eq (run_from_eq row27489Orientation.signs 32 20 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321532195707350974021303210a6b9a9b663959265957392735273907396537053a952a2814031a621652163215321602150219570735043509740213032106395 box27489_11_gram3_run32_eq (box27489_11_gram3_run64_eq))

def box27489_11_gram3 : Tree 12 := .close 84 0x9652953292616521659096baa6b9a9b6927352739073965370539162a9529152a261a62165216321532195707350974021303210a6b9a9b663959265957392735273907396537053a952a2814031a621652163215321602150219570735043509740213032106395437592649573927352739073507396539253a2814251423165216321502154705370437073502130732063203210532160215021213095735073927032707320
private theorem box27489_11_gram3_checked : box27489_11_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_11_gram3_run (by decide +kernel)

private def box27489_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram2_right.bind (run row27489Orientation.signs 15 0x502196702130762032106094967021307620609496709573607232707130))).map Grid.toRows)
private def box27489_11_gram4_run0 : Option (Grid 12) := box27489_11_gram4_run0Rows.map Grid.ofRows
private theorem box27489_11_gram4_run0_eq : (box27489_11_gram2_right.bind (run row27489Orientation.signs 15 0x502196702130762032106094967021307620609496709573607232707130)) = box27489_11_gram4_run0 := by decide +kernel

private theorem box27489_11_gram4_run : box27489_11_gram2_right.bind (run row27489Orientation.signs 15 0x502196702130762032106094967021307620609496709573607232707130) = box27489_11_gram4_run0 :=
  box27489_11_gram4_run0_eq

private def box27489_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram4_run0 0 0 1 7 (-130104802720620) false).map Grid.toRows)
private def box27489_11_gram4_left : Option (Grid 12) := box27489_11_gram4_leftRows.map Grid.ofRows
private theorem box27489_11_gram4_left_eq : splitChild? row27489Orientation.signs box27489_11_gram4_run0 0 0 1 7 (-130104802720620) false = box27489_11_gram4_left := by decide +kernel

private def box27489_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram4_run0 0 0 1 7 (-130104802720620) true).map Grid.toRows)
private def box27489_11_gram4_right : Option (Grid 12) := box27489_11_gram4_rightRows.map Grid.ofRows
private theorem box27489_11_gram4_right_eq : splitChild? row27489Orientation.signs box27489_11_gram4_run0 0 0 1 7 (-130104802720620) true = box27489_11_gram4_right := by decide +kernel

private def box27489_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram4_left.bind (run row27489Orientation.signs 25 0x96baa6b9a9b6a97597649573a681a75186219670954021307620a17560946174907386726072a78154718271327176217310))).map Grid.toRows)
private def box27489_11_gram5_run0 : Option (Grid 12) := box27489_11_gram5_run0Rows.map Grid.ofRows
private theorem box27489_11_gram5_run0_eq : (box27489_11_gram4_left.bind (run row27489Orientation.signs 25 0x96baa6b9a9b6a97597649573a681a75186219670954021307620a17560946174907386726072a78154718271327176217310)) = box27489_11_gram5_run0 := by decide +kernel

private theorem box27489_11_gram5_run : box27489_11_gram4_left.bind (run row27489Orientation.signs 25 0x96baa6b9a9b6a97597649573a681a75186219670954021307620a17560946174907386726072a78154718271327176217310) = box27489_11_gram5_run0 :=
  box27489_11_gram5_run0_eq

def box27489_11_gram5 : Tree 12 := .close 25 0x96baa6b9a9b6a97597649573a681a75186219670954021307620a17560946174907386726072a78154718271327176217310
private theorem box27489_11_gram5_checked : box27489_11_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_11_gram5_run (by decide +kernel)

private def box27489_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram4_right.bind (run row27489Orientation.signs 20 0x60949764403196704350925353415041403143509540762060949264504142314031435054714371))).map Grid.toRows)
private def box27489_11_gram6_run0 : Option (Grid 12) := box27489_11_gram6_run0Rows.map Grid.ofRows
private theorem box27489_11_gram6_run0_eq : (box27489_11_gram4_right.bind (run row27489Orientation.signs 20 0x60949764403196704350925353415041403143509540762060949264504142314031435054714371)) = box27489_11_gram6_run0 := by decide +kernel

private theorem box27489_11_gram6_run : box27489_11_gram4_right.bind (run row27489Orientation.signs 20 0x60949764403196704350925353415041403143509540762060949264504142314031435054714371) = box27489_11_gram6_run0 :=
  box27489_11_gram6_run0_eq

private def box27489_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram6_run0 0 0 0 7 (68067499461109) false).map Grid.toRows)
private def box27489_11_gram6_left : Option (Grid 12) := box27489_11_gram6_leftRows.map Grid.ofRows
private theorem box27489_11_gram6_left_eq : splitChild? row27489Orientation.signs box27489_11_gram6_run0 0 0 0 7 (68067499461109) false = box27489_11_gram6_left := by decide +kernel

private def box27489_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram6_run0 0 0 0 7 (68067499461109) true).map Grid.toRows)
private def box27489_11_gram6_right : Option (Grid 12) := box27489_11_gram6_rightRows.map Grid.ofRows
private theorem box27489_11_gram6_right_eq : splitChild? row27489Orientation.signs box27489_11_gram6_run0 0 0 0 7 (68067499461109) true = box27489_11_gram6_right := by decide +kernel

private def box27489_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram6_left.bind (run row27489Orientation.signs 32 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762160215021927042704350213076203210529760946174976492649073507396724251534140316021502192704270435021307620321060949764926490735073427142515341403176216021502196704350213061749764957350739670327076207310))).map Grid.toRows)
private def box27489_11_gram7_run0 : Option (Grid 12) := box27489_11_gram7_run0Rows.map Grid.ofRows
private theorem box27489_11_gram7_run0_eq : (box27489_11_gram6_left.bind (run row27489Orientation.signs 32 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762160215021927042704350213076203210529760946174976492649073507396724251534140316021502192704270435021307620321060949764926490735073427142515341403176216021502196704350213061749764957350739670327076207310)) = box27489_11_gram7_run0 := by decide +kernel

private def box27489_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram7_run0.bind (run row27489Orientation.signs 32 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b952976094917461749764926490735073967286729072a9529532a2814251534140317621602150219270427043502130762032105297609461749764926490735073967242515341))).map Grid.toRows)
private def box27489_11_gram7_run32 : Option (Grid 12) := box27489_11_gram7_run32Rows.map Grid.ofRows
private theorem box27489_11_gram7_run32_eq : (box27489_11_gram7_run0.bind (run row27489Orientation.signs 32 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b952976094917461749764926490735073967286729072a9529532a2814251534140317621602150219270427043502130762032105297609461749764926490735073967242515341)) = box27489_11_gram7_run32 := by decide +kernel

private def box27489_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram7_run32.bind (run row27489Orientation.signs 32 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b95297609491746174))).map Grid.toRows)
private def box27489_11_gram7_run64 : Option (Grid 12) := box27489_11_gram7_run64Rows.map Grid.ofRows
private theorem box27489_11_gram7_run64_eq : (box27489_11_gram7_run32.bind (run row27489Orientation.signs 32 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b95297609491746174)) = box27489_11_gram7_run64 := by decide +kernel

private def box27489_11_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram7_run64.bind (run row27489Orientation.signs 17 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621))).map Grid.toRows)
private def box27489_11_gram7_run96 : Option (Grid 12) := box27489_11_gram7_run96Rows.map Grid.ofRows
private theorem box27489_11_gram7_run96_eq : (box27489_11_gram7_run64.bind (run row27489Orientation.signs 17 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621)) = box27489_11_gram7_run96 := by decide +kernel

private theorem box27489_11_gram7_run : box27489_11_gram6_left.bind (run row27489Orientation.signs 113 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762160215021927042704350213076203210529760946174976492649073507396724251534140316021502192704270435021307620321060949764926490735073427142515341403176216021502196704350213061749764957350739670327076207310) = box27489_11_gram7_run96 :=
  run_from_eq row27489Orientation.signs 32 81 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762160215021927042704350213076203210529760946174976492649073507396724251534140316021502192704270435021307620321060949764926490735073427142515341403176216021502196704350213061749764957350739670327076207310 box27489_11_gram7_run0_eq (run_from_eq row27489Orientation.signs 32 49 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b952976094917461749764926490735073967286729072a9529532a2814251534140317621602150219270427043502130762032105297609461749764926490735073967242515341 box27489_11_gram7_run32_eq (run_from_eq row27489Orientation.signs 32 17 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b95297609491746174 box27489_11_gram7_run64_eq (box27489_11_gram7_run96_eq)))

def box27489_11_gram7 : Tree 12 := .close 113 0x9760762096baa6b9a9b66094905396729072a9529532a681a2619541923140317621602191303210a6b95297a9b691756174976492649073967286729072a9529532a681a261425153417621927042704350213076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762160215021927042704350213076203210529760946174976492649073507396724251534140316021502192704270435021307620321060949764926490735073427142515341403176216021502196704350213061749764957350739670327076207310
private theorem box27489_11_gram7_checked : box27489_11_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_11_gram7_run (by decide +kernel)

private def box27489_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310))).map Grid.toRows)
private def box27489_11_gram8_run0 : Option (Grid 12) := box27489_11_gram8_run0Rows.map Grid.ofRows
private theorem box27489_11_gram8_run0_eq : (box27489_11_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310)) = box27489_11_gram8_run0 := by decide +kernel

private theorem box27489_11_gram8_run : box27489_11_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310) = box27489_11_gram8_run0 :=
  box27489_11_gram8_run0_eq

def box27489_11_gram8 : Tree 12 := .close 8 0x70969764907360729670764076207310
private theorem box27489_11_gram8_checked : box27489_11_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27489_11_gram8_run (by decide +kernel)

def box27489_11_gram6 : Tree 12 := .split 20 0x60949764403196704350925353415041403143509540762060949264504142314031435054714371 0 7 (68067499461109) box27489_11_gram7 box27489_11_gram8
private theorem box27489_11_gram6_checked : box27489_11_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_11_gram6_run box27489_11_gram6_left_eq box27489_11_gram6_right_eq box27489_11_gram7_checked box27489_11_gram8_checked

def box27489_11_gram4 : Tree 12 := .split 15 0x502196702130762032106094967021307620609496709573607232707130 1 7 (-130104802720620) box27489_11_gram5 box27489_11_gram6
private theorem box27489_11_gram4_checked : box27489_11_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_11_gram4_run box27489_11_gram4_left_eq box27489_11_gram4_right_eq box27489_11_gram5_checked box27489_11_gram6_checked

def box27489_11_gram2 : Tree 12 := .split 5 0x95419173547173217130 0 7 (53876989775772) box27489_11_gram3 box27489_11_gram4
private theorem box27489_11_gram2_checked : box27489_11_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_11_gram2_run box27489_11_gram2_left_eq box27489_11_gram2_right_eq box27489_11_gram3_checked box27489_11_gram4_checked

private def box27489_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310))).map Grid.toRows)
private def box27489_11_gram9_run0 : Option (Grid 12) := box27489_11_gram9_run0Rows.map Grid.ofRows
private theorem box27489_11_gram9_run0_eq : (box27489_11_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310)) = box27489_11_gram9_run0 := by decide +kernel

private theorem box27489_11_gram9_run : box27489_11_gram1_right.bind (run row27489Orientation.signs 10 0x9064907360727690967073106072703171307310) = box27489_11_gram9_run0 :=
  box27489_11_gram9_run0_eq

def box27489_11_gram9 : Tree 12 := .close 10 0x9064907360727690967073106072703171307310
private theorem box27489_11_gram9_checked : box27489_11_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_11_gram9_run (by decide +kernel)

def box27489_11_gram1 : Tree 12 := .split 15 0x32102130321021303210a175617471302130a287a7818271327170417621 0 7 (82258009146447) box27489_11_gram2 box27489_11_gram9
private theorem box27489_11_gram1_checked : box27489_11_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_11_gram1_run box27489_11_gram1_left_eq box27489_11_gram1_right_eq box27489_11_gram2_checked box27489_11_gram9_checked

private def box27489_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174))).map Grid.toRows)
private def box27489_11_gram10_run0 : Option (Grid 12) := box27489_11_gram10_run0Rows.map Grid.ofRows
private theorem box27489_11_gram10_run0_eq : (box27489_11_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174)) = box27489_11_gram10_run0 := by decide +kernel

private theorem box27489_11_gram10_run : box27489_11_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174) = box27489_11_gram10_run0 :=
  box27489_11_gram10_run0_eq

private def box27489_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram10_run0 0 0 0 7 (104090658646029) false).map Grid.toRows)
private def box27489_11_gram10_left : Option (Grid 12) := box27489_11_gram10_leftRows.map Grid.ofRows
private theorem box27489_11_gram10_left_eq : splitChild? row27489Orientation.signs box27489_11_gram10_run0 0 0 0 7 (104090658646029) false = box27489_11_gram10_left := by decide +kernel

private def box27489_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram10_run0 0 0 0 7 (104090658646029) true).map Grid.toRows)
private def box27489_11_gram10_right : Option (Grid 12) := box27489_11_gram10_rightRows.map Grid.ofRows
private theorem box27489_11_gram10_right_eq : splitChild? row27489Orientation.signs box27489_11_gram10_run0 0 0 0 7 (104090658646029) true = box27489_11_gram10_right := by decide +kernel

private theorem box27489_11_gram11_run : box27489_11_gram10_left.bind (run row27489Orientation.signs 0 0x0) = box27489_11_gram10_left :=
  run_from_zero row27489Orientation.signs 0 box27489_11_gram10_left

private def box27489_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram10_left 0 0 1 7 (-72342937682809) false).map Grid.toRows)
private def box27489_11_gram11_left : Option (Grid 12) := box27489_11_gram11_leftRows.map Grid.ofRows
private theorem box27489_11_gram11_left_eq : splitChild? row27489Orientation.signs box27489_11_gram10_left 0 0 1 7 (-72342937682809) false = box27489_11_gram11_left := by decide +kernel

private def box27489_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram10_left 0 0 1 7 (-72342937682809) true).map Grid.toRows)
private def box27489_11_gram11_right : Option (Grid 12) := box27489_11_gram11_rightRows.map Grid.ofRows
private theorem box27489_11_gram11_right_eq : splitChild? row27489Orientation.signs box27489_11_gram10_left 0 0 1 7 (-72342937682809) true = box27489_11_gram11_right := by decide +kernel

private theorem box27489_11_gram12_run : box27489_11_gram11_left.bind (run row27489Orientation.signs 0 0x0) = box27489_11_gram11_left :=
  run_from_zero row27489Orientation.signs 0 box27489_11_gram11_left

private def box27489_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram11_left 0 0 0 7 (64793314525563) false).map Grid.toRows)
private def box27489_11_gram12_left : Option (Grid 12) := box27489_11_gram12_leftRows.map Grid.ofRows
private theorem box27489_11_gram12_left_eq : splitChild? row27489Orientation.signs box27489_11_gram11_left 0 0 0 7 (64793314525563) false = box27489_11_gram12_left := by decide +kernel

private def box27489_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram11_left 0 0 0 7 (64793314525563) true).map Grid.toRows)
private def box27489_11_gram12_right : Option (Grid 12) := box27489_11_gram12_rightRows.map Grid.ofRows
private theorem box27489_11_gram12_right_eq : splitChild? row27489Orientation.signs box27489_11_gram11_left 0 0 0 7 (64793314525563) true = box27489_11_gram12_right := by decide +kernel

private def box27489_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram12_left.bind (run row27489Orientation.signs 13 0x7320321042512130321054712130632032106021502121303270))).map Grid.toRows)
private def box27489_11_gram13_run0 : Option (Grid 12) := box27489_11_gram13_run0Rows.map Grid.ofRows
private theorem box27489_11_gram13_run0_eq : (box27489_11_gram12_left.bind (run row27489Orientation.signs 13 0x7320321042512130321054712130632032106021502121303270)) = box27489_11_gram13_run0 := by decide +kernel

private theorem box27489_11_gram13_run : box27489_11_gram12_left.bind (run row27489Orientation.signs 13 0x7320321042512130321054712130632032106021502121303270) = box27489_11_gram13_run0 :=
  box27489_11_gram13_run0_eq

private def box27489_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram13_run0 0 0 0 7 (45144642465330) false).map Grid.toRows)
private def box27489_11_gram13_left : Option (Grid 12) := box27489_11_gram13_leftRows.map Grid.ofRows
private theorem box27489_11_gram13_left_eq : splitChild? row27489Orientation.signs box27489_11_gram13_run0 0 0 0 7 (45144642465330) false = box27489_11_gram13_left := by decide +kernel

private def box27489_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram13_run0 0 0 0 7 (45144642465330) true).map Grid.toRows)
private def box27489_11_gram13_right : Option (Grid 12) := box27489_11_gram13_rightRows.map Grid.ofRows
private theorem box27489_11_gram13_right_eq : splitChild? row27489Orientation.signs box27489_11_gram13_run0 0 0 0 7 (45144642465330) true = box27489_11_gram13_right := by decide +kernel

private def box27489_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram13_left.bind (run row27489Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27489_11_gram14_run0 : Option (Grid 12) := box27489_11_gram14_run0Rows.map Grid.ofRows
private theorem box27489_11_gram14_run0_eq : (box27489_11_gram13_left.bind (run row27489Orientation.signs 2 0x73207310)) = box27489_11_gram14_run0 := by decide +kernel

private theorem box27489_11_gram14_run : box27489_11_gram13_left.bind (run row27489Orientation.signs 2 0x73207310) = box27489_11_gram14_run0 :=
  box27489_11_gram14_run0_eq

def box27489_11_gram14 : Tree 12 := .close 2 0x73207310
private theorem box27489_11_gram14_checked : box27489_11_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27489_11_gram14_run (by decide +kernel)

private def box27489_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram13_right.bind (run row27489Orientation.signs 32 0x9563965365929532954192316321213061205310521032106395917560949264916496539532427150714051954192316521632191707130213073205310521032106394617492649653427150717621652163215321502143704270954021305073547140719541327071307310))).map Grid.toRows)
private def box27489_11_gram15_run0 : Option (Grid 12) := box27489_11_gram15_run0Rows.map Grid.ofRows
private theorem box27489_11_gram15_run0_eq : (box27489_11_gram13_right.bind (run row27489Orientation.signs 32 0x9563965365929532954192316321213061205310521032106395917560949264916496539532427150714051954192316521632191707130213073205310521032106394617492649653427150717621652163215321502143704270954021305073547140719541327071307310)) = box27489_11_gram15_run0 := by decide +kernel

private def box27489_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram15_run0.bind (run row27489Orientation.signs 23 0x95639653659295329541923163212130612053105210321063959175609492649164965395324271507140519541))).map Grid.toRows)
private def box27489_11_gram15_run32 : Option (Grid 12) := box27489_11_gram15_run32Rows.map Grid.ofRows
private theorem box27489_11_gram15_run32_eq : (box27489_11_gram15_run0.bind (run row27489Orientation.signs 23 0x95639653659295329541923163212130612053105210321063959175609492649164965395324271507140519541)) = box27489_11_gram15_run32 := by decide +kernel

private theorem box27489_11_gram15_run : box27489_11_gram13_right.bind (run row27489Orientation.signs 55 0x9563965365929532954192316321213061205310521032106395917560949264916496539532427150714051954192316521632191707130213073205310521032106394617492649653427150717621652163215321502143704270954021305073547140719541327071307310) = box27489_11_gram15_run32 :=
  run_from_eq row27489Orientation.signs 32 23 0x9563965365929532954192316321213061205310521032106395917560949264916496539532427150714051954192316521632191707130213073205310521032106394617492649653427150717621652163215321502143704270954021305073547140719541327071307310 box27489_11_gram15_run0_eq (box27489_11_gram15_run32_eq)

def box27489_11_gram15 : Tree 12 := .close 55 0x9563965365929532954192316321213061205310521032106395917560949264916496539532427150714051954192316521632191707130213073205310521032106394617492649653427150717621652163215321502143704270954021305073547140719541327071307310
private theorem box27489_11_gram15_checked : box27489_11_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_11_gram15_run (by decide +kernel)

def box27489_11_gram13 : Tree 12 := .split 13 0x7320321042512130321054712130632032106021502121303270 0 7 (45144642465330) box27489_11_gram14 box27489_11_gram15
private theorem box27489_11_gram13_checked : box27489_11_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_11_gram13_run box27489_11_gram13_left_eq box27489_11_gram13_right_eq box27489_11_gram14_checked box27489_11_gram15_checked

private theorem box27489_11_gram16_run : box27489_11_gram12_right.bind (run row27489Orientation.signs 0 0x0) = box27489_11_gram12_right :=
  run_from_zero row27489Orientation.signs 0 box27489_11_gram12_right

private def box27489_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram12_right 0 0 1 7 (-93702362062832) false).map Grid.toRows)
private def box27489_11_gram16_left : Option (Grid 12) := box27489_11_gram16_leftRows.map Grid.ofRows
private theorem box27489_11_gram16_left_eq : splitChild? row27489Orientation.signs box27489_11_gram12_right 0 0 1 7 (-93702362062832) false = box27489_11_gram16_left := by decide +kernel

private def box27489_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram12_right 0 0 1 7 (-93702362062832) true).map Grid.toRows)
private def box27489_11_gram16_right : Option (Grid 12) := box27489_11_gram16_rightRows.map Grid.ofRows
private theorem box27489_11_gram16_right_eq : splitChild? row27489Orientation.signs box27489_11_gram12_right 0 0 1 7 (-93702362062832) true = box27489_11_gram16_right := by decide +kernel

private def box27489_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram16_left.bind (run row27489Orientation.signs 32 0x9253954191749764954032109264954150219670216042766174976496707620976460729670764076206094607296707640762060949670762060949670762060949670607254717621))).map Grid.toRows)
private def box27489_11_gram17_run0 : Option (Grid 12) := box27489_11_gram17_run0Rows.map Grid.ofRows
private theorem box27489_11_gram17_run0_eq : (box27489_11_gram16_left.bind (run row27489Orientation.signs 32 0x9253954191749764954032109264954150219670216042766174976496707620976460729670764076206094607296707640762060949670762060949670762060949670607254717621)) = box27489_11_gram17_run0 := by decide +kernel

private def box27489_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram17_run0.bind (run row27489Orientation.signs 5 0x92539541917497649540))).map Grid.toRows)
private def box27489_11_gram17_run32 : Option (Grid 12) := box27489_11_gram17_run32Rows.map Grid.ofRows
private theorem box27489_11_gram17_run32_eq : (box27489_11_gram17_run0.bind (run row27489Orientation.signs 5 0x92539541917497649540)) = box27489_11_gram17_run32 := by decide +kernel

private theorem box27489_11_gram17_run : box27489_11_gram16_left.bind (run row27489Orientation.signs 37 0x9253954191749764954032109264954150219670216042766174976496707620976460729670764076206094607296707640762060949670762060949670762060949670607254717621) = box27489_11_gram17_run32 :=
  run_from_eq row27489Orientation.signs 32 5 0x9253954191749764954032109264954150219670216042766174976496707620976460729670764076206094607296707640762060949670762060949670762060949670607254717621 box27489_11_gram17_run0_eq (box27489_11_gram17_run32_eq)

private def box27489_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram17_run32 0 0 0 7 (84441986585796) false).map Grid.toRows)
private def box27489_11_gram17_left : Option (Grid 12) := box27489_11_gram17_leftRows.map Grid.ofRows
private theorem box27489_11_gram17_left_eq : splitChild? row27489Orientation.signs box27489_11_gram17_run32 0 0 0 7 (84441986585796) false = box27489_11_gram17_left := by decide +kernel

private def box27489_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram17_run32 0 0 0 7 (84441986585796) true).map Grid.toRows)
private def box27489_11_gram17_right : Option (Grid 12) := box27489_11_gram17_rightRows.map Grid.ofRows
private theorem box27489_11_gram17_right_eq : splitChild? row27489Orientation.signs box27489_11_gram17_run32 0 0 0 7 (84441986585796) true = box27489_11_gram17_right := by decide +kernel

private def box27489_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram17_left.bind (run row27489Orientation.signs 11 0x21303210502192702130427691749764967032707620))).map Grid.toRows)
private def box27489_11_gram18_run0 : Option (Grid 12) := box27489_11_gram18_run0Rows.map Grid.ofRows
private theorem box27489_11_gram18_run0_eq : (box27489_11_gram17_left.bind (run row27489Orientation.signs 11 0x21303210502192702130427691749764967032707620)) = box27489_11_gram18_run0 := by decide +kernel

private theorem box27489_11_gram18_run : box27489_11_gram17_left.bind (run row27489Orientation.signs 11 0x21303210502192702130427691749764967032707620) = box27489_11_gram18_run0 :=
  box27489_11_gram18_run0_eq

private def box27489_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram18_run0 0 0 1 7 (-104382074252844) false).map Grid.toRows)
private def box27489_11_gram18_left : Option (Grid 12) := box27489_11_gram18_leftRows.map Grid.ofRows
private theorem box27489_11_gram18_left_eq : splitChild? row27489Orientation.signs box27489_11_gram18_run0 0 0 1 7 (-104382074252844) false = box27489_11_gram18_left := by decide +kernel

private def box27489_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram18_run0 0 0 1 7 (-104382074252844) true).map Grid.toRows)
private def box27489_11_gram18_right : Option (Grid 12) := box27489_11_gram18_rightRows.map Grid.ofRows
private theorem box27489_11_gram18_right_eq : splitChild? row27489Orientation.signs box27489_11_gram18_run0 0 0 1 7 (-104382074252844) true = box27489_11_gram18_right := by decide +kernel

private def box27489_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram18_left.bind (run row27489Orientation.signs 32 0x976276909670927097607620709690766094905360729541534150217690967043509540213076205097329560949764926491649072607242519541769096709130762052979176907661749764926460724251954153419670427043507640954076206094547143714071))).map Grid.toRows)
private def box27489_11_gram19_run0 : Option (Grid 12) := box27489_11_gram19_run0Rows.map Grid.ofRows
private theorem box27489_11_gram19_run0_eq : (box27489_11_gram18_left.bind (run row27489Orientation.signs 32 0x976276909670927097607620709690766094905360729541534150217690967043509540213076205097329560949764926491649072607242519541769096709130762052979176907661749764926460724251954153419670427043507640954076206094547143714071)) = box27489_11_gram19_run0 := by decide +kernel

private def box27489_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram19_run0.bind (run row27489Orientation.signs 22 0x9762769096709270976076207096907660949053607295415341502176909670435095402130762050973295))).map Grid.toRows)
private def box27489_11_gram19_run32 : Option (Grid 12) := box27489_11_gram19_run32Rows.map Grid.ofRows
private theorem box27489_11_gram19_run32_eq : (box27489_11_gram19_run0.bind (run row27489Orientation.signs 22 0x9762769096709270976076207096907660949053607295415341502176909670435095402130762050973295)) = box27489_11_gram19_run32 := by decide +kernel

private theorem box27489_11_gram19_run : box27489_11_gram18_left.bind (run row27489Orientation.signs 54 0x976276909670927097607620709690766094905360729541534150217690967043509540213076205097329560949764926491649072607242519541769096709130762052979176907661749764926460724251954153419670427043507640954076206094547143714071) = box27489_11_gram19_run32 :=
  run_from_eq row27489Orientation.signs 32 22 0x976276909670927097607620709690766094905360729541534150217690967043509540213076205097329560949764926491649072607242519541769096709130762052979176907661749764926460724251954153419670427043507640954076206094547143714071 box27489_11_gram19_run0_eq (box27489_11_gram19_run32_eq)

def box27489_11_gram19 : Tree 12 := .close 54 0x976276909670927097607620709690766094905360729541534150217690967043509540213076205097329560949764926491649072607242519541769096709130762052979176907661749764926460724251954153419670427043507640954076206094547143714071
private theorem box27489_11_gram19_checked : box27489_11_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box27489_11_gram19_run (by decide +kernel)

private def box27489_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071))).map Grid.toRows)
private def box27489_11_gram20_run0 : Option (Grid 12) := box27489_11_gram20_run0Rows.map Grid.ofRows
private theorem box27489_11_gram20_run0_eq : (box27489_11_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071)) = box27489_11_gram20_run0 := by decide +kernel

private theorem box27489_11_gram20_run : box27489_11_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071) = box27489_11_gram20_run0 :=
  box27489_11_gram20_run0_eq

def box27489_11_gram20 : Tree 12 := .close 6 0x709660727640762060944071
private theorem box27489_11_gram20_checked : box27489_11_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box27489_11_gram20_run (by decide +kernel)

def box27489_11_gram18 : Tree 12 := .split 11 0x21303210502192702130427691749764967032707620 1 7 (-104382074252844) box27489_11_gram19 box27489_11_gram20
private theorem box27489_11_gram18_checked : box27489_11_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box27489_11_gram18_run box27489_11_gram18_left_eq box27489_11_gram18_right_eq box27489_11_gram19_checked box27489_11_gram20_checked

private def box27489_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram17_right.bind (run row27489Orientation.signs 6 0x967497629670927076407620))).map Grid.toRows)
private def box27489_11_gram21_run0 : Option (Grid 12) := box27489_11_gram21_run0Rows.map Grid.ofRows
private theorem box27489_11_gram21_run0_eq : (box27489_11_gram17_right.bind (run row27489Orientation.signs 6 0x967497629670927076407620)) = box27489_11_gram21_run0 := by decide +kernel

private theorem box27489_11_gram21_run : box27489_11_gram17_right.bind (run row27489Orientation.signs 6 0x967497629670927076407620) = box27489_11_gram21_run0 :=
  box27489_11_gram21_run0_eq

def box27489_11_gram21 : Tree 12 := .close 6 0x967497629670927076407620
private theorem box27489_11_gram21_checked : box27489_11_gram21.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box27489_11_gram21_run (by decide +kernel)

def box27489_11_gram17 : Tree 12 := .split 37 0x9253954191749764954032109264954150219670216042766174976496707620976460729670764076206094607296707640762060949670762060949670762060949670607254717621 0 7 (84441986585796) box27489_11_gram18 box27489_11_gram21
private theorem box27489_11_gram17_checked : box27489_11_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27489_11_gram17_run box27489_11_gram17_left_eq box27489_11_gram17_right_eq box27489_11_gram18_checked box27489_11_gram21_checked

private def box27489_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram16_right.bind (run row27489Orientation.signs 27 0x617476209264925360727641954132104276926565749174617497649670216076206094954196707620609491746072967154717641))).map Grid.toRows)
private def box27489_11_gram22_run0 : Option (Grid 12) := box27489_11_gram22_run0Rows.map Grid.ofRows
private theorem box27489_11_gram22_run0_eq : (box27489_11_gram16_right.bind (run row27489Orientation.signs 27 0x617476209264925360727641954132104276926565749174617497649670216076206094954196707620609491746072967154717641)) = box27489_11_gram22_run0 := by decide +kernel

private theorem box27489_11_gram22_run : box27489_11_gram16_right.bind (run row27489Orientation.signs 27 0x617476209264925360727641954132104276926565749174617497649670216076206094954196707620609491746072967154717641) = box27489_11_gram22_run0 :=
  box27489_11_gram22_run0_eq

private def box27489_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram22_run0 0 0 0 7 (83743940578036) false).map Grid.toRows)
private def box27489_11_gram22_left : Option (Grid 12) := box27489_11_gram22_leftRows.map Grid.ofRows
private theorem box27489_11_gram22_left_eq : splitChild? row27489Orientation.signs box27489_11_gram22_run0 0 0 0 7 (83743940578036) false = box27489_11_gram22_left := by decide +kernel

private def box27489_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_11_gram22_run0 0 0 0 7 (83743940578036) true).map Grid.toRows)
private def box27489_11_gram22_right : Option (Grid 12) := box27489_11_gram22_rightRows.map Grid.ofRows
private theorem box27489_11_gram22_right_eq : splitChild? row27489Orientation.signs box27489_11_gram22_run0 0 0 0 7 (83743940578036) true = box27489_11_gram22_right := by decide +kernel

private def box27489_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram22_left.bind (run row27489Orientation.signs 11 0x70966072967076407620609497646072407176419670))).map Grid.toRows)
private def box27489_11_gram23_run0 : Option (Grid 12) := box27489_11_gram23_run0Rows.map Grid.ofRows
private theorem box27489_11_gram23_run0_eq : (box27489_11_gram22_left.bind (run row27489Orientation.signs 11 0x70966072967076407620609497646072407176419670)) = box27489_11_gram23_run0 := by decide +kernel

private theorem box27489_11_gram23_run : box27489_11_gram22_left.bind (run row27489Orientation.signs 11 0x70966072967076407620609497646072407176419670) = box27489_11_gram23_run0 :=
  box27489_11_gram23_run0_eq

def box27489_11_gram23 : Tree 12 := .close 11 0x70966072967076407620609497646072407176419670
private theorem box27489_11_gram23_checked : box27489_11_gram23.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27489_11_gram23_run (by decide +kernel)

private def box27489_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram22_right.bind (run row27489Orientation.signs 6 0x967497629670927076407620))).map Grid.toRows)
private def box27489_11_gram24_run0 : Option (Grid 12) := box27489_11_gram24_run0Rows.map Grid.ofRows
private theorem box27489_11_gram24_run0_eq : (box27489_11_gram22_right.bind (run row27489Orientation.signs 6 0x967497629670927076407620)) = box27489_11_gram24_run0 := by decide +kernel

private theorem box27489_11_gram24_run : box27489_11_gram22_right.bind (run row27489Orientation.signs 6 0x967497629670927076407620) = box27489_11_gram24_run0 :=
  box27489_11_gram24_run0_eq

def box27489_11_gram24 : Tree 12 := .close 6 0x967497629670927076407620
private theorem box27489_11_gram24_checked : box27489_11_gram24.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27489_11_gram24_run (by decide +kernel)

def box27489_11_gram22 : Tree 12 := .split 27 0x617476209264925360727641954132104276926565749174617497649670216076206094954196707620609491746072967154717641 0 7 (83743940578036) box27489_11_gram23 box27489_11_gram24
private theorem box27489_11_gram22_checked : box27489_11_gram22.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27489_11_gram22_run box27489_11_gram22_left_eq box27489_11_gram22_right_eq box27489_11_gram23_checked box27489_11_gram24_checked

def box27489_11_gram16 : Tree 12 := .split 0 0x0 1 7 (-93702362062832) box27489_11_gram17 box27489_11_gram22
private theorem box27489_11_gram16_checked : box27489_11_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27489_11_gram16_run box27489_11_gram16_left_eq box27489_11_gram16_right_eq box27489_11_gram17_checked box27489_11_gram22_checked

def box27489_11_gram12 : Tree 12 := .split 0 0x0 0 7 (64793314525563) box27489_11_gram13 box27489_11_gram16
private theorem box27489_11_gram12_checked : box27489_11_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27489_11_gram12_run box27489_11_gram12_left_eq box27489_11_gram12_right_eq box27489_11_gram13_checked box27489_11_gram16_checked

private def box27489_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram11_right.bind (run row27489Orientation.signs 32 0x521021766174507170517641762150212130321050747154706254714051327021507310609450747154706296715471764150212160609471549671547176419170))).map Grid.toRows)
private def box27489_11_gram25_run0 : Option (Grid 12) := box27489_11_gram25_run0Rows.map Grid.ofRows
private theorem box27489_11_gram25_run0_eq : (box27489_11_gram11_right.bind (run row27489Orientation.signs 32 0x521021766174507170517641762150212130321050747154706254714051327021507310609450747154706296715471764150212160609471549671547176419170)) = box27489_11_gram25_run0 := by decide +kernel

private def box27489_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram25_run0.bind (run row27489Orientation.signs 1 0x5210))).map Grid.toRows)
private def box27489_11_gram25_run32 : Option (Grid 12) := box27489_11_gram25_run32Rows.map Grid.ofRows
private theorem box27489_11_gram25_run32_eq : (box27489_11_gram25_run0.bind (run row27489Orientation.signs 1 0x5210)) = box27489_11_gram25_run32 := by decide +kernel

private theorem box27489_11_gram25_run : box27489_11_gram11_right.bind (run row27489Orientation.signs 33 0x521021766174507170517641762150212130321050747154706254714051327021507310609450747154706296715471764150212160609471549671547176419170) = box27489_11_gram25_run32 :=
  run_from_eq row27489Orientation.signs 32 1 0x521021766174507170517641762150212130321050747154706254714051327021507310609450747154706296715471764150212160609471549671547176419170 box27489_11_gram25_run0_eq (box27489_11_gram25_run32_eq)

def box27489_11_gram25 : Tree 12 := .close 33 0x521021766174507170517641762150212130321050747154706254714051327021507310609450747154706296715471764150212160609471549671547176419170
private theorem box27489_11_gram25_checked : box27489_11_gram25.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27489_11_gram25_run (by decide +kernel)

def box27489_11_gram11 : Tree 12 := .split 0 0x0 1 7 (-72342937682809) box27489_11_gram12 box27489_11_gram25
private theorem box27489_11_gram11_checked : box27489_11_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27489_11_gram11_run box27489_11_gram11_left_eq box27489_11_gram11_right_eq box27489_11_gram12_checked box27489_11_gram25_checked

private def box27489_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_11_gram10_right.bind (run row27489Orientation.signs 14 0x90646072769096707620609460729670764076206094607296717640))).map Grid.toRows)
private def box27489_11_gram26_run0 : Option (Grid 12) := box27489_11_gram26_run0Rows.map Grid.ofRows
private theorem box27489_11_gram26_run0_eq : (box27489_11_gram10_right.bind (run row27489Orientation.signs 14 0x90646072769096707620609460729670764076206094607296717640)) = box27489_11_gram26_run0 := by decide +kernel

private theorem box27489_11_gram26_run : box27489_11_gram10_right.bind (run row27489Orientation.signs 14 0x90646072769096707620609460729670764076206094607296717640) = box27489_11_gram26_run0 :=
  box27489_11_gram26_run0_eq

def box27489_11_gram26 : Tree 12 := .close 14 0x90646072769096707620609460729670764076206094607296717640
private theorem box27489_11_gram26_checked : box27489_11_gram26.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27489_11_gram26_run (by decide +kernel)

def box27489_11_gram10 : Tree 12 := .split 3 0x609496719174 0 7 (104090658646029) box27489_11_gram11 box27489_11_gram26
private theorem box27489_11_gram10_checked : box27489_11_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_11_gram10_run box27489_11_gram10_left_eq box27489_11_gram10_right_eq box27489_11_gram11_checked box27489_11_gram26_checked

def box27489_11_gram0 : Tree 12 := .split 1 0x7094 1 7 (-115061786442855) box27489_11_gram1 box27489_11_gram10
private theorem box27489_11_gram0_checked : box27489_11_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_11_start = true :=
  Tree.checkToFrom_split_eq box27489_11_gram0_run box27489_11_gram0_left_eq box27489_11_gram0_right_eq box27489_11_gram1_checked box27489_11_gram10_checked

def box27489_11 : CoherenceTree 12 := .box box27489_11_gram0

theorem box27489_11_checked : box27489_11.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27489_11_gram0)
    box27489_11_start_eq box27489_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
