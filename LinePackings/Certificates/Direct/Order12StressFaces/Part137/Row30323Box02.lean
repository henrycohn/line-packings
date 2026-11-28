module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30323 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30323_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30323Pattern row30323Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box30323_2_start : Option (Grid 12) := box30323_2_startRows.map Grid.ofRows
private theorem box30323_2_start_eq : (some (angleStart row30323Pattern row30323Cuts (206743370393976, 207482242207841))) = box30323_2_start := by decide +kernel

private def box30323_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_2_start.bind (run row30323Orientation.signs 21 0x7195a17591b474a992a571a5b195a195719595ba72baa4b954b995b7a4b753a782a671b572a591b498a3))).map Grid.toRows)
private def box30323_2_gram0_run0 : Option (Grid 12) := box30323_2_gram0_run0Rows.map Grid.ofRows
private theorem box30323_2_gram0_run0_eq : (box30323_2_start.bind (run row30323Orientation.signs 21 0x7195a17591b474a992a571a5b195a195719595ba72baa4b954b995b7a4b753a782a671b572a591b498a3)) = box30323_2_gram0_run0 := by decide +kernel

private theorem box30323_2_gram0_run : box30323_2_start.bind (run row30323Orientation.signs 21 0x7195a17591b474a992a571a5b195a195719595ba72baa4b954b995b7a4b753a782a671b572a591b498a3) = box30323_2_gram0_run0 :=
  box30323_2_gram0_run0_eq

private def box30323_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_2_gram0_run0 0 0 8 9 (81741371909209) false).map Grid.toRows)
private def box30323_2_gram0_left : Option (Grid 12) := box30323_2_gram0_leftRows.map Grid.ofRows
private theorem box30323_2_gram0_left_eq : splitChild? row30323Orientation.signs box30323_2_gram0_run0 0 0 8 9 (81741371909209) false = box30323_2_gram0_left := by decide +kernel

private def box30323_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_2_gram0_run0 0 0 8 9 (81741371909209) true).map Grid.toRows)
private def box30323_2_gram0_right : Option (Grid 12) := box30323_2_gram0_rightRows.map Grid.ofRows
private theorem box30323_2_gram0_right_eq : splitChild? row30323Orientation.signs box30323_2_gram0_run0 0 0 8 9 (81741371909209) true = box30323_2_gram0_right := by decide +kernel

private def box30323_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_2_gram0_left.bind (run row30323Orientation.signs 15 0x429681a5768592856594618487b985b965a8986464988795986485b96498))).map Grid.toRows)
private def box30323_2_gram1_run0 : Option (Grid 12) := box30323_2_gram1_run0Rows.map Grid.ofRows
private theorem box30323_2_gram1_run0_eq : (box30323_2_gram0_left.bind (run row30323Orientation.signs 15 0x429681a5768592856594618487b985b965a8986464988795986485b96498)) = box30323_2_gram1_run0 := by decide +kernel

private theorem box30323_2_gram1_run : box30323_2_gram0_left.bind (run row30323Orientation.signs 15 0x429681a5768592856594618487b985b965a8986464988795986485b96498) = box30323_2_gram1_run0 :=
  box30323_2_gram1_run0_eq

private def box30323_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_2_gram1_run0 0 0 8 9 (52756503464389) false).map Grid.toRows)
private def box30323_2_gram1_left : Option (Grid 12) := box30323_2_gram1_leftRows.map Grid.ofRows
private theorem box30323_2_gram1_left_eq : splitChild? row30323Orientation.signs box30323_2_gram1_run0 0 0 8 9 (52756503464389) false = box30323_2_gram1_left := by decide +kernel

private def box30323_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_2_gram1_run0 0 0 8 9 (52756503464389) true).map Grid.toRows)
private def box30323_2_gram1_right : Option (Grid 12) := box30323_2_gram1_rightRows.map Grid.ofRows
private theorem box30323_2_gram1_right_eq : splitChild? row30323Orientation.signs box30323_2_gram1_run0 0 0 8 9 (52756503464389) true = box30323_2_gram1_right := by decide +kernel

private def box30323_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_2_gram1_left.bind (run row30323Orientation.signs 1 0x9684))).map Grid.toRows)
private def box30323_2_gram2_run0 : Option (Grid 12) := box30323_2_gram2_run0Rows.map Grid.ofRows
private theorem box30323_2_gram2_run0_eq : (box30323_2_gram1_left.bind (run row30323Orientation.signs 1 0x9684)) = box30323_2_gram2_run0 := by decide +kernel

private theorem box30323_2_gram2_run : box30323_2_gram1_left.bind (run row30323Orientation.signs 1 0x9684) = box30323_2_gram2_run0 :=
  box30323_2_gram2_run0_eq

def box30323_2_gram2 : Tree 12 := .close 1 0x9684
private theorem box30323_2_gram2_checked : box30323_2_gram2.checkToFrom row30323Orientation.signs (fun _ => false) box30323_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30323_2_gram2_run (by decide +kernel)

private def box30323_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_2_gram1_right.bind (run row30323Orientation.signs 32 0x63216170213031207610321032a8a3b731b782a621a6a285a1756184617482a37183708380526052b3617051502132602130312074a976b863a832a8b69831b7b38782a621a681a57195a28591b4b69465946184617421746032a8b987b985b9a4b954b9b49864988296))).map Grid.toRows)
private def box30323_2_gram3_run0 : Option (Grid 12) := box30323_2_gram3_run0Rows.map Grid.ofRows
private theorem box30323_2_gram3_run0_eq : (box30323_2_gram1_right.bind (run row30323Orientation.signs 32 0x63216170213031207610321032a8a3b731b782a621a6a285a1756184617482a37183708380526052b3617051502132602130312074a976b863a832a8b69831b7b38782a621a681a57195a28591b4b69465946184617421746032a8b987b985b9a4b954b9b49864988296)) = box30323_2_gram3_run0 := by decide +kernel

private def box30323_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_2_gram3_run0.bind (run row30323Orientation.signs 21 0x63216170213031207610321032a8a3b731b782a621a6a285a1756184617482a37183708380526052b361))).map Grid.toRows)
private def box30323_2_gram3_run32 : Option (Grid 12) := box30323_2_gram3_run32Rows.map Grid.ofRows
private theorem box30323_2_gram3_run32_eq : (box30323_2_gram3_run0.bind (run row30323Orientation.signs 21 0x63216170213031207610321032a8a3b731b782a621a6a285a1756184617482a37183708380526052b361)) = box30323_2_gram3_run32 := by decide +kernel

private theorem box30323_2_gram3_run : box30323_2_gram1_right.bind (run row30323Orientation.signs 53 0x63216170213031207610321032a8a3b731b782a621a6a285a1756184617482a37183708380526052b3617051502132602130312074a976b863a832a8b69831b7b38782a621a681a57195a28591b4b69465946184617421746032a8b987b985b9a4b954b9b49864988296) = box30323_2_gram3_run32 :=
  run_from_eq row30323Orientation.signs 32 21 0x63216170213031207610321032a8a3b731b782a621a6a285a1756184617482a37183708380526052b3617051502132602130312074a976b863a832a8b69831b7b38782a621a681a57195a28591b4b69465946184617421746032a8b987b985b9a4b954b9b49864988296 box30323_2_gram3_run0_eq (box30323_2_gram3_run32_eq)

def box30323_2_gram3 : Tree 12 := .close 53 0x63216170213031207610321032a8a3b731b782a621a6a285a1756184617482a37183708380526052b3617051502132602130312074a976b863a832a8b69831b7b38782a621a681a57195a28591b4b69465946184617421746032a8b987b985b9a4b954b9b49864988296
private theorem box30323_2_gram3_checked : box30323_2_gram3.checkToFrom row30323Orientation.signs (fun _ => false) box30323_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30323_2_gram3_run (by decide +kernel)

def box30323_2_gram1 : Tree 12 := .split 15 0x429681a5768592856594618487b985b965a8986464988795986485b96498 8 9 (52756503464389) box30323_2_gram2 box30323_2_gram3
private theorem box30323_2_gram1_checked : box30323_2_gram1.checkToFrom row30323Orientation.signs (fun _ => false) box30323_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30323_2_gram1_run box30323_2_gram1_left_eq box30323_2_gram1_right_eq box30323_2_gram2_checked box30323_2_gram3_checked

private def box30323_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_2_gram0_right.bind (run row30323Orientation.signs 7 0x217572a893b787b993a86498b398))).map Grid.toRows)
private def box30323_2_gram4_run0 : Option (Grid 12) := box30323_2_gram4_run0Rows.map Grid.ofRows
private theorem box30323_2_gram4_run0_eq : (box30323_2_gram0_right.bind (run row30323Orientation.signs 7 0x217572a893b787b993a86498b398)) = box30323_2_gram4_run0 := by decide +kernel

private theorem box30323_2_gram4_run : box30323_2_gram0_right.bind (run row30323Orientation.signs 7 0x217572a893b787b993a86498b398) = box30323_2_gram4_run0 :=
  box30323_2_gram4_run0_eq

private def box30323_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_2_gram4_run0 0 0 8 9 (111496540664767) false).map Grid.toRows)
private def box30323_2_gram4_left : Option (Grid 12) := box30323_2_gram4_leftRows.map Grid.ofRows
private theorem box30323_2_gram4_left_eq : splitChild? row30323Orientation.signs box30323_2_gram4_run0 0 0 8 9 (111496540664767) false = box30323_2_gram4_left := by decide +kernel

private def box30323_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_2_gram4_run0 0 0 8 9 (111496540664767) true).map Grid.toRows)
private def box30323_2_gram4_right : Option (Grid 12) := box30323_2_gram4_rightRows.map Grid.ofRows
private theorem box30323_2_gram4_right_eq : splitChild? row30323Orientation.signs box30323_2_gram4_run0 0 0 8 9 (111496540664767) true = box30323_2_gram4_right := by decide +kernel

private def box30323_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_2_gram4_left.bind (run row30323Orientation.signs 28 0x908680a3906380a26052a05190515021213032a8829621b53195b285a2859285a17565a853a88296928591b46594a8b985b954b9b4986498))).map Grid.toRows)
private def box30323_2_gram5_run0 : Option (Grid 12) := box30323_2_gram5_run0Rows.map Grid.ofRows
private theorem box30323_2_gram5_run0_eq : (box30323_2_gram4_left.bind (run row30323Orientation.signs 28 0x908680a3906380a26052a05190515021213032a8829621b53195b285a2859285a17565a853a88296928591b46594a8b985b954b9b4986498)) = box30323_2_gram5_run0 := by decide +kernel

private theorem box30323_2_gram5_run : box30323_2_gram4_left.bind (run row30323Orientation.signs 28 0x908680a3906380a26052a05190515021213032a8829621b53195b285a2859285a17565a853a88296928591b46594a8b985b954b9b4986498) = box30323_2_gram5_run0 :=
  box30323_2_gram5_run0_eq

def box30323_2_gram5 : Tree 12 := .close 28 0x908680a3906380a26052a05190515021213032a8829621b53195b285a2859285a17565a853a88296928591b46594a8b985b954b9b4986498
private theorem box30323_2_gram5_checked : box30323_2_gram5.checkToFrom row30323Orientation.signs (fun _ => false) box30323_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30323_2_gram5_run (by decide +kernel)

private def box30323_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_2_gram4_right.bind (run row30323Orientation.signs 28 0x932121303120321092a832a821878296319593758194928487a342714251213087b953b931b993a872a832a8b3988296429692868794a893))).map Grid.toRows)
private def box30323_2_gram6_run0 : Option (Grid 12) := box30323_2_gram6_run0Rows.map Grid.ofRows
private theorem box30323_2_gram6_run0_eq : (box30323_2_gram4_right.bind (run row30323Orientation.signs 28 0x932121303120321092a832a821878296319593758194928487a342714251213087b953b931b993a872a832a8b3988296429692868794a893)) = box30323_2_gram6_run0 := by decide +kernel

private theorem box30323_2_gram6_run : box30323_2_gram4_right.bind (run row30323Orientation.signs 28 0x932121303120321092a832a821878296319593758194928487a342714251213087b953b931b993a872a832a8b3988296429692868794a893) = box30323_2_gram6_run0 :=
  box30323_2_gram6_run0_eq

def box30323_2_gram6 : Tree 12 := .close 28 0x932121303120321092a832a821878296319593758194928487a342714251213087b953b931b993a872a832a8b3988296429692868794a893
private theorem box30323_2_gram6_checked : box30323_2_gram6.checkToFrom row30323Orientation.signs (fun _ => false) box30323_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box30323_2_gram6_run (by decide +kernel)

def box30323_2_gram4 : Tree 12 := .split 7 0x217572a893b787b993a86498b398 8 9 (111496540664767) box30323_2_gram5 box30323_2_gram6
private theorem box30323_2_gram4_checked : box30323_2_gram4.checkToFrom row30323Orientation.signs (fun _ => false) box30323_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30323_2_gram4_run box30323_2_gram4_left_eq box30323_2_gram4_right_eq box30323_2_gram5_checked box30323_2_gram6_checked

def box30323_2_gram0 : Tree 12 := .split 21 0x7195a17591b474a992a571a5b195a195719595ba72baa4b954b995b7a4b753a782a671b572a591b498a3 8 9 (81741371909209) box30323_2_gram1 box30323_2_gram4
private theorem box30323_2_gram0_checked : box30323_2_gram0.checkToFrom row30323Orientation.signs (fun _ => false) box30323_2_start = true :=
  Tree.checkToFrom_split_eq box30323_2_gram0_run box30323_2_gram0_left_eq box30323_2_gram0_right_eq box30323_2_gram1_checked box30323_2_gram4_checked

def box30323_2 : CoherenceTree 12 := .box box30323_2_gram0

theorem box30323_2_checked : box30323_2.withAngles row30323Pattern row30323Orientation.signs row30323Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30323Pattern) (s := row30323Orientation.signs) (cuts := row30323Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box30323_2_gram0)
    box30323_2_start_eq box30323_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
