module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27956_5_start : Option (Grid 12) := box27956_5_startRows.map Grid.ofRows
private theorem box27956_5_start_eq : (some (angleStart row27956Pattern row27956Cuts (207482242207841, 207851678114774))) = box27956_5_start := by decide +kernel

private def box27956_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_start.bind (run row27956Orientation.signs 12 0x435032105021215098b17381857184714371854150212150))).map Grid.toRows)
private def box27956_5_gram0_run0 : Option (Grid 12) := box27956_5_gram0_run0Rows.map Grid.ofRows
private theorem box27956_5_gram0_run0_eq : (box27956_5_start.bind (run row27956Orientation.signs 12 0x435032105021215098b17381857184714371854150212150)) = box27956_5_gram0_run0 := by decide +kernel

private theorem box27956_5_gram0_run : box27956_5_start.bind (run row27956Orientation.signs 12 0x435032105021215098b17381857184714371854150212150) = box27956_5_gram0_run0 :=
  box27956_5_gram0_run0_eq

private def box27956_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_5_gram0_run0 0 0 3 7 (102570999380162) false).map Grid.toRows)
private def box27956_5_gram0_left : Option (Grid 12) := box27956_5_gram0_leftRows.map Grid.ofRows
private theorem box27956_5_gram0_left_eq : splitChild? row27956Orientation.signs box27956_5_gram0_run0 0 0 3 7 (102570999380162) false = box27956_5_gram0_left := by decide +kernel

private def box27956_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_5_gram0_run0 0 0 3 7 (102570999380162) true).map Grid.toRows)
private def box27956_5_gram0_right : Option (Grid 12) := box27956_5_gram0_rightRows.map Grid.ofRows
private theorem box27956_5_gram0_right_eq : splitChild? row27956Orientation.signs box27956_5_gram0_run0 0 0 3 7 (102570999380162) true = box27956_5_gram0_right := by decide +kernel

private theorem box27956_5_gram1_run : box27956_5_gram0_left.bind (run row27956Orientation.signs 0 0x0) = box27956_5_gram0_left :=
  run_from_zero row27956Orientation.signs 0 box27956_5_gram0_left

private def box27956_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_5_gram0_left 0 0 3 7 (63488359122206) false).map Grid.toRows)
private def box27956_5_gram1_left : Option (Grid 12) := box27956_5_gram1_leftRows.map Grid.ofRows
private theorem box27956_5_gram1_left_eq : splitChild? row27956Orientation.signs box27956_5_gram0_left 0 0 3 7 (63488359122206) false = box27956_5_gram1_left := by decide +kernel

private def box27956_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_5_gram0_left 0 0 3 7 (63488359122206) true).map Grid.toRows)
private def box27956_5_gram1_right : Option (Grid 12) := box27956_5_gram1_rightRows.map Grid.ofRows
private theorem box27956_5_gram1_right_eq : splitChild? row27956Orientation.signs box27956_5_gram0_left 0 0 3 7 (63488359122206) true = box27956_5_gram1_right := by decide +kernel

private def box27956_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram1_left.bind (run row27956Orientation.signs 25 0xa274a754a593a753a352a74252714271327153414231213032a5a3955273a253a35243715341327032a5a395437553717031))).map Grid.toRows)
private def box27956_5_gram2_run0 : Option (Grid 12) := box27956_5_gram2_run0Rows.map Grid.ofRows
private theorem box27956_5_gram2_run0_eq : (box27956_5_gram1_left.bind (run row27956Orientation.signs 25 0xa274a754a593a753a352a74252714271327153414231213032a5a3955273a253a35243715341327032a5a395437553717031)) = box27956_5_gram2_run0 := by decide +kernel

private theorem box27956_5_gram2_run : box27956_5_gram1_left.bind (run row27956Orientation.signs 25 0xa274a754a593a753a352a74252714271327153414231213032a5a3955273a253a35243715341327032a5a395437553717031) = box27956_5_gram2_run0 :=
  box27956_5_gram2_run0_eq

def box27956_5_gram2 : Tree 12 := .close 25 0xa274a754a593a753a352a74252714271327153414231213032a5a3955273a253a35243715341327032a5a395437553717031
private theorem box27956_5_gram2_checked : box27956_5_gram2.checkToFrom row27956Orientation.signs (fun _ => false) box27956_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27956_5_gram2_run (by decide +kernel)

private def box27956_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram1_right.bind (run row27956Orientation.signs 32 0x32a594756084a2539253a06252712130321064a832a56084a893a253a852a352827152712130321064a892a532a5a893a852a352827152712130321032a5a893a25364a29852a3528271527142712130321032a5a253925352712130321092a532a5a3959753a2539253905353414231403121303210857184714371213032a5a395437581738073537150717031))).map Grid.toRows)
private def box27956_5_gram3_run0 : Option (Grid 12) := box27956_5_gram3_run0Rows.map Grid.ofRows
private theorem box27956_5_gram3_run0_eq : (box27956_5_gram1_right.bind (run row27956Orientation.signs 32 0x32a594756084a2539253a06252712130321064a832a56084a893a253a852a352827152712130321064a892a532a5a893a852a352827152712130321032a5a893a25364a29852a3528271527142712130321032a5a253925352712130321092a532a5a3959753a2539253905353414231403121303210857184714371213032a5a395437581738073537150717031)) = box27956_5_gram3_run0 := by decide +kernel

private def box27956_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram3_run0.bind (run row27956Orientation.signs 32 0x32a594756084a2539253a06252712130321064a832a56084a893a253a852a352827152712130321064a892a532a5a893a852a352827152712130321032a5a893a25364a29852a352827152714271))).map Grid.toRows)
private def box27956_5_gram3_run32 : Option (Grid 12) := box27956_5_gram3_run32Rows.map Grid.ofRows
private theorem box27956_5_gram3_run32_eq : (box27956_5_gram3_run0.bind (run row27956Orientation.signs 32 0x32a594756084a2539253a06252712130321064a832a56084a893a253a852a352827152712130321064a892a532a5a893a852a352827152712130321032a5a893a25364a29852a352827152714271)) = box27956_5_gram3_run32 := by decide +kernel

private def box27956_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram3_run32.bind (run row27956Orientation.signs 7 0x32a594756084a2539253a0625271))).map Grid.toRows)
private def box27956_5_gram3_run64 : Option (Grid 12) := box27956_5_gram3_run64Rows.map Grid.ofRows
private theorem box27956_5_gram3_run64_eq : (box27956_5_gram3_run32.bind (run row27956Orientation.signs 7 0x32a594756084a2539253a0625271)) = box27956_5_gram3_run64 := by decide +kernel

private theorem box27956_5_gram3_run : box27956_5_gram1_right.bind (run row27956Orientation.signs 71 0x32a594756084a2539253a06252712130321064a832a56084a893a253a852a352827152712130321064a892a532a5a893a852a352827152712130321032a5a893a25364a29852a3528271527142712130321032a5a253925352712130321092a532a5a3959753a2539253905353414231403121303210857184714371213032a5a395437581738073537150717031) = box27956_5_gram3_run64 :=
  run_from_eq row27956Orientation.signs 32 39 0x32a594756084a2539253a06252712130321064a832a56084a893a253a852a352827152712130321064a892a532a5a893a852a352827152712130321032a5a893a25364a29852a3528271527142712130321032a5a253925352712130321092a532a5a3959753a2539253905353414231403121303210857184714371213032a5a395437581738073537150717031 box27956_5_gram3_run0_eq (run_from_eq row27956Orientation.signs 32 7 0x32a594756084a2539253a06252712130321064a832a56084a893a253a852a352827152712130321064a892a532a5a893a852a352827152712130321032a5a893a25364a29852a352827152714271 box27956_5_gram3_run32_eq (box27956_5_gram3_run64_eq))

private def box27956_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_5_gram3_run64 0 0 3 7 (83029679251184) false).map Grid.toRows)
private def box27956_5_gram3_left : Option (Grid 12) := box27956_5_gram3_leftRows.map Grid.ofRows
private theorem box27956_5_gram3_left_eq : splitChild? row27956Orientation.signs box27956_5_gram3_run64 0 0 3 7 (83029679251184) false = box27956_5_gram3_left := by decide +kernel

private def box27956_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_5_gram3_run64 0 0 3 7 (83029679251184) true).map Grid.toRows)
private def box27956_5_gram3_right : Option (Grid 12) := box27956_5_gram3_rightRows.map Grid.ofRows
private theorem box27956_5_gram3_right_eq : splitChild? row27956Orientation.signs box27956_5_gram3_run64 0 0 3 7 (83029679251184) true = box27956_5_gram3_right := by decide +kernel

private def box27956_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram3_left.bind (run row27956Orientation.signs 16 0x3120219792a532a5a395a574a793978391739753a352a7429732537142713271))).map Grid.toRows)
private def box27956_5_gram4_run0 : Option (Grid 12) := box27956_5_gram4_run0Rows.map Grid.ofRows
private theorem box27956_5_gram4_run0_eq : (box27956_5_gram3_left.bind (run row27956Orientation.signs 16 0x3120219792a532a5a395a574a793978391739753a352a7429732537142713271)) = box27956_5_gram4_run0 := by decide +kernel

private theorem box27956_5_gram4_run : box27956_5_gram3_left.bind (run row27956Orientation.signs 16 0x3120219792a532a5a395a574a793978391739753a352a7429732537142713271) = box27956_5_gram4_run0 :=
  box27956_5_gram4_run0_eq

def box27956_5_gram4 : Tree 12 := .close 16 0x3120219792a532a5a395a574a793978391739753a352a7429732537142713271
private theorem box27956_5_gram4_checked : box27956_5_gram4.checkToFrom row27956Orientation.signs (fun _ => false) box27956_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27956_5_gram4_run (by decide +kernel)

private def box27956_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram3_right.bind (run row27956Orientation.signs 32 0x90a880a498a3a89380939873907380737092a0729072a862a352a742a281847192718271527142713271534140319721a79021309720321082a692a532a5a395a184a89397838173a253a0539053a54391435043a062a852a35253714371827152715071703194a021303210))).map Grid.toRows)
private def box27956_5_gram5_run0 : Option (Grid 12) := box27956_5_gram5_run0Rows.map Grid.ofRows
private theorem box27956_5_gram5_run0_eq : (box27956_5_gram3_right.bind (run row27956Orientation.signs 32 0x90a880a498a3a89380939873907380737092a0729072a862a352a742a281847192718271527142713271534140319721a79021309720321082a692a532a5a395a184a89397838173a253a0539053a54391435043a062a852a35253714371827152715071703194a021303210)) = box27956_5_gram5_run0 := by decide +kernel

private def box27956_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram5_run0.bind (run row27956Orientation.signs 22 0x90a880a498a3a89380939873907380737092a0729072a862a352a742a2818471927182715271427132715341))).map Grid.toRows)
private def box27956_5_gram5_run32 : Option (Grid 12) := box27956_5_gram5_run32Rows.map Grid.ofRows
private theorem box27956_5_gram5_run32_eq : (box27956_5_gram5_run0.bind (run row27956Orientation.signs 22 0x90a880a498a3a89380939873907380737092a0729072a862a352a742a2818471927182715271427132715341)) = box27956_5_gram5_run32 := by decide +kernel

private theorem box27956_5_gram5_run : box27956_5_gram3_right.bind (run row27956Orientation.signs 54 0x90a880a498a3a89380939873907380737092a0729072a862a352a742a281847192718271527142713271534140319721a79021309720321082a692a532a5a395a184a89397838173a253a0539053a54391435043a062a852a35253714371827152715071703194a021303210) = box27956_5_gram5_run32 :=
  run_from_eq row27956Orientation.signs 32 22 0x90a880a498a3a89380939873907380737092a0729072a862a352a742a281847192718271527142713271534140319721a79021309720321082a692a532a5a395a184a89397838173a253a0539053a54391435043a062a852a35253714371827152715071703194a021303210 box27956_5_gram5_run0_eq (box27956_5_gram5_run32_eq)

def box27956_5_gram5 : Tree 12 := .close 54 0x90a880a498a3a89380939873907380737092a0729072a862a352a742a281847192718271527142713271534140319721a79021309720321082a692a532a5a395a184a89397838173a253a0539053a54391435043a062a852a35253714371827152715071703194a021303210
private theorem box27956_5_gram5_checked : box27956_5_gram5.checkToFrom row27956Orientation.signs (fun _ => false) box27956_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27956_5_gram5_run (by decide +kernel)

def box27956_5_gram3 : Tree 12 := .split 71 0x32a594756084a2539253a06252712130321064a832a56084a893a253a852a352827152712130321064a892a532a5a893a852a352827152712130321032a5a893a25364a29852a3528271527142712130321032a5a253925352712130321092a532a5a3959753a2539253905353414231403121303210857184714371213032a5a395437581738073537150717031 3 7 (83029679251184) box27956_5_gram4 box27956_5_gram5
private theorem box27956_5_gram3_checked : box27956_5_gram3.checkToFrom row27956Orientation.signs (fun _ => false) box27956_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27956_5_gram3_run box27956_5_gram3_left_eq box27956_5_gram3_right_eq box27956_5_gram4_checked box27956_5_gram5_checked

def box27956_5_gram1 : Tree 12 := .split 0 0x0 3 7 (63488359122206) box27956_5_gram2 box27956_5_gram3
private theorem box27956_5_gram1_checked : box27956_5_gram1.checkToFrom row27956Orientation.signs (fun _ => false) box27956_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27956_5_gram1_run box27956_5_gram1_left_eq box27956_5_gram1_right_eq box27956_5_gram2_checked box27956_5_gram3_checked

private def box27956_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram0_right.bind (run row27956Orientation.signs 32 0x92a5a574a274a79397839283957382739753a352a742527142717321532121303210328782a6a286a395a295a893978392838273a852a352827152717321532121303210a8b9a395a29598b39283827152712130531032109875b384978321739753925342535043b35243713271))).map Grid.toRows)
private def box27956_5_gram6_run0 : Option (Grid 12) := box27956_5_gram6_run0Rows.map Grid.ofRows
private theorem box27956_5_gram6_run0_eq : (box27956_5_gram0_right.bind (run row27956Orientation.signs 32 0x92a5a574a274a79397839283957382739753a352a742527142717321532121303210328782a6a286a395a295a893978392838273a852a352827152717321532121303210a8b9a395a29598b39283827152712130531032109875b384978321739753925342535043b35243713271)) = box27956_5_gram6_run0 := by decide +kernel

private def box27956_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_5_gram6_run0.bind (run row27956Orientation.signs 23 0x92a5a574a274a79397839283957382739753a352a742527142717321532121303210328782a6a286a395a295a893))).map Grid.toRows)
private def box27956_5_gram6_run32 : Option (Grid 12) := box27956_5_gram6_run32Rows.map Grid.ofRows
private theorem box27956_5_gram6_run32_eq : (box27956_5_gram6_run0.bind (run row27956Orientation.signs 23 0x92a5a574a274a79397839283957382739753a352a742527142717321532121303210328782a6a286a395a295a893)) = box27956_5_gram6_run32 := by decide +kernel

private theorem box27956_5_gram6_run : box27956_5_gram0_right.bind (run row27956Orientation.signs 55 0x92a5a574a274a79397839283957382739753a352a742527142717321532121303210328782a6a286a395a295a893978392838273a852a352827152717321532121303210a8b9a395a29598b39283827152712130531032109875b384978321739753925342535043b35243713271) = box27956_5_gram6_run32 :=
  run_from_eq row27956Orientation.signs 32 23 0x92a5a574a274a79397839283957382739753a352a742527142717321532121303210328782a6a286a395a295a893978392838273a852a352827152717321532121303210a8b9a395a29598b39283827152712130531032109875b384978321739753925342535043b35243713271 box27956_5_gram6_run0_eq (box27956_5_gram6_run32_eq)

def box27956_5_gram6 : Tree 12 := .close 55 0x92a5a574a274a79397839283957382739753a352a742527142717321532121303210328782a6a286a395a295a893978392838273a852a352827152717321532121303210a8b9a395a29598b39283827152712130531032109875b384978321739753925342535043b35243713271
private theorem box27956_5_gram6_checked : box27956_5_gram6.checkToFrom row27956Orientation.signs (fun _ => false) box27956_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box27956_5_gram6_run (by decide +kernel)

def box27956_5_gram0 : Tree 12 := .split 12 0x435032105021215098b17381857184714371854150212150 3 7 (102570999380162) box27956_5_gram1 box27956_5_gram6
private theorem box27956_5_gram0_checked : box27956_5_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_5_start = true :=
  Tree.checkToFrom_split_eq box27956_5_gram0_run box27956_5_gram0_left_eq box27956_5_gram0_right_eq box27956_5_gram1_checked box27956_5_gram6_checked

def box27956_5 : CoherenceTree 12 := .box box27956_5_gram0

theorem box27956_5_checked : box27956_5.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27956_5_gram0)
    box27956_5_start_eq box27956_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
