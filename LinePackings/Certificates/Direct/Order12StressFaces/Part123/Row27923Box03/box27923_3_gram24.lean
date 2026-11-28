module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03.Bounds

/-! # Gram checks for row 27923 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram4_right.bind (run row27923Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27923_3_gram24_run0 : Option (Grid 12) := box27923_3_gram24_run0Rows.map Grid.ofRows
private theorem box27923_3_gram24_run0_eq : (box27923_3_gram4_right.bind (run row27923Orientation.signs 1 0xb753)) = box27923_3_gram24_run0 := by decide +kernel

private theorem box27923_3_gram24_run : box27923_3_gram4_right.bind (run row27923Orientation.signs 1 0xb753) = box27923_3_gram24_run0 :=
  box27923_3_gram24_run0_eq

private def box27923_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram24_run0 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27923_3_gram24_left : Option (Grid 12) := box27923_3_gram24_leftRows.map Grid.ofRows
private theorem box27923_3_gram24_left_eq : splitChild? row27923Orientation.signs box27923_3_gram24_run0 0 0 1 7 (-63937605559043) false = box27923_3_gram24_left := by decide +kernel

private def box27923_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram24_run0 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27923_3_gram24_right : Option (Grid 12) := box27923_3_gram24_rightRows.map Grid.ofRows
private theorem box27923_3_gram24_right_eq : splitChild? row27923Orientation.signs box27923_3_gram24_run0 0 0 1 7 (-63937605559043) true = box27923_3_gram24_right := by decide +kernel

private def box27923_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram24_left.bind (run row27923Orientation.signs 20 0x32107032428121303210213032102130321095722130321092838273732121303210213082713271))).map Grid.toRows)
private def box27923_3_gram25_run0 : Option (Grid 12) := box27923_3_gram25_run0Rows.map Grid.ofRows
private theorem box27923_3_gram25_run0_eq : (box27923_3_gram24_left.bind (run row27923Orientation.signs 20 0x32107032428121303210213032102130321095722130321092838273732121303210213082713271)) = box27923_3_gram25_run0 := by decide +kernel

private theorem box27923_3_gram25_run : box27923_3_gram24_left.bind (run row27923Orientation.signs 20 0x32107032428121303210213032102130321095722130321092838273732121303210213082713271) = box27923_3_gram25_run0 :=
  box27923_3_gram25_run0_eq

private def box27923_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram25_run0 0 0 1 7 (-79618204594615) false).map Grid.toRows)
private def box27923_3_gram25_left : Option (Grid 12) := box27923_3_gram25_leftRows.map Grid.ofRows
private theorem box27923_3_gram25_left_eq : splitChild? row27923Orientation.signs box27923_3_gram25_run0 0 0 1 7 (-79618204594615) false = box27923_3_gram25_left := by decide +kernel

private def box27923_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram25_run0 0 0 1 7 (-79618204594615) true).map Grid.toRows)
private def box27923_3_gram25_right : Option (Grid 12) := box27923_3_gram25_rightRows.map Grid.ofRows
private theorem box27923_3_gram25_right_eq : splitChild? row27923Orientation.signs box27923_3_gram25_run0 0 0 1 7 (-79618204594615) true = box27923_3_gram25_right := by decide +kernel

private def box27923_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram25_left.bind (run row27923Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27923_3_gram26_run0 : Option (Grid 12) := box27923_3_gram26_run0Rows.map Grid.ofRows
private theorem box27923_3_gram26_run0_eq : (box27923_3_gram25_left.bind (run row27923Orientation.signs 1 0x3271)) = box27923_3_gram26_run0 := by decide +kernel

private theorem box27923_3_gram26_run : box27923_3_gram25_left.bind (run row27923Orientation.signs 1 0x3271) = box27923_3_gram26_run0 :=
  box27923_3_gram26_run0_eq

def box27923_3_gram26 : Tree 12 := .close 1 0x3271
private theorem box27923_3_gram26_checked : box27923_3_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27923_3_gram26_run (by decide +kernel)

private def box27923_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram25_right.bind (run row27923Orientation.signs 3 0x547143715271))).map Grid.toRows)
private def box27923_3_gram27_run0 : Option (Grid 12) := box27923_3_gram27_run0Rows.map Grid.ofRows
private theorem box27923_3_gram27_run0_eq : (box27923_3_gram25_right.bind (run row27923Orientation.signs 3 0x547143715271)) = box27923_3_gram27_run0 := by decide +kernel

private theorem box27923_3_gram27_run : box27923_3_gram25_right.bind (run row27923Orientation.signs 3 0x547143715271) = box27923_3_gram27_run0 :=
  box27923_3_gram27_run0_eq

private def box27923_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram27_run0 0 0 3 7 (127655233593023) false).map Grid.toRows)
private def box27923_3_gram27_left : Option (Grid 12) := box27923_3_gram27_leftRows.map Grid.ofRows
private theorem box27923_3_gram27_left_eq : splitChild? row27923Orientation.signs box27923_3_gram27_run0 0 0 3 7 (127655233593023) false = box27923_3_gram27_left := by decide +kernel

private def box27923_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram27_run0 0 0 3 7 (127655233593023) true).map Grid.toRows)
private def box27923_3_gram27_right : Option (Grid 12) := box27923_3_gram27_rightRows.map Grid.ofRows
private theorem box27923_3_gram27_right_eq : splitChild? row27923Orientation.signs box27923_3_gram27_run0 0 0 3 7 (127655233593023) true = box27923_3_gram27_right := by decide +kernel

private def box27923_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram27_left.bind (run row27923Orientation.signs 16 0x64b363206052b2535043b4755273b75363528132532150219783827380737031))).map Grid.toRows)
private def box27923_3_gram28_run0 : Option (Grid 12) := box27923_3_gram28_run0Rows.map Grid.ofRows
private theorem box27923_3_gram28_run0_eq : (box27923_3_gram27_left.bind (run row27923Orientation.signs 16 0x64b363206052b2535043b4755273b75363528132532150219783827380737031)) = box27923_3_gram28_run0 := by decide +kernel

private theorem box27923_3_gram28_run : box27923_3_gram27_left.bind (run row27923Orientation.signs 16 0x64b363206052b2535043b4755273b75363528132532150219783827380737031) = box27923_3_gram28_run0 :=
  box27923_3_gram28_run0_eq

private def box27923_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram28_run0 0 0 1 7 (-71777905076829) false).map Grid.toRows)
private def box27923_3_gram28_left : Option (Grid 12) := box27923_3_gram28_leftRows.map Grid.ofRows
private theorem box27923_3_gram28_left_eq : splitChild? row27923Orientation.signs box27923_3_gram28_run0 0 0 1 7 (-71777905076829) false = box27923_3_gram28_left := by decide +kernel

private def box27923_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram28_run0 0 0 1 7 (-71777905076829) true).map Grid.toRows)
private def box27923_3_gram28_right : Option (Grid 12) := box27923_3_gram28_rightRows.map Grid.ofRows
private theorem box27923_3_gram28_right_eq : splitChild? row27923Orientation.signs box27923_3_gram28_run0 0 0 1 7 (-71777905076829) true = box27923_3_gram28_right := by decide +kernel

private def box27923_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram28_left.bind (run row27923Orientation.signs 29 0x96a464b3b4539652635295715271532194804350213065b392839183827391739073635265328132803270324081847154714371827152713271))).map Grid.toRows)
private def box27923_3_gram29_run0 : Option (Grid 12) := box27923_3_gram29_run0Rows.map Grid.ofRows
private theorem box27923_3_gram29_run0_eq : (box27923_3_gram28_left.bind (run row27923Orientation.signs 29 0x96a464b3b4539652635295715271532194804350213065b392839183827391739073635265328132803270324081847154714371827152713271)) = box27923_3_gram29_run0 := by decide +kernel

private theorem box27923_3_gram29_run : box27923_3_gram28_left.bind (run row27923Orientation.signs 29 0x96a464b3b4539652635295715271532194804350213065b392839183827391739073635265328132803270324081847154714371827152713271) = box27923_3_gram29_run0 :=
  box27923_3_gram29_run0_eq

def box27923_3_gram29 : Tree 12 := .close 29 0x96a464b3b4539652635295715271532194804350213065b392839183827391739073635265328132803270324081847154714371827152713271
private theorem box27923_3_gram29_checked : box27923_3_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27923_3_gram29_run (by decide +kernel)

private def box27923_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram28_right.bind (run row27923Orientation.signs 30 0x312032b6639596a465b364b3b453b25363529571532194809650435065b3957391739073807365b26372635276424081847154714371527142717031))).map Grid.toRows)
private def box27923_3_gram30_run0 : Option (Grid 12) := box27923_3_gram30_run0Rows.map Grid.ofRows
private theorem box27923_3_gram30_run0_eq : (box27923_3_gram28_right.bind (run row27923Orientation.signs 30 0x312032b6639596a465b364b3b453b25363529571532194809650435065b3957391739073807365b26372635276424081847154714371527142717031)) = box27923_3_gram30_run0 := by decide +kernel

private theorem box27923_3_gram30_run : box27923_3_gram28_right.bind (run row27923Orientation.signs 30 0x312032b6639596a465b364b3b453b25363529571532194809650435065b3957391739073807365b26372635276424081847154714371527142717031) = box27923_3_gram30_run0 :=
  box27923_3_gram30_run0_eq

def box27923_3_gram30 : Tree 12 := .close 30 0x312032b6639596a465b364b3b453b25363529571532194809650435065b3957391739073807365b26372635276424081847154714371527142717031
private theorem box27923_3_gram30_checked : box27923_3_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box27923_3_gram30_run (by decide +kernel)

def box27923_3_gram28 : Tree 12 := .split 16 0x64b363206052b2535043b4755273b75363528132532150219783827380737031 1 7 (-71777905076829) box27923_3_gram29 box27923_3_gram30
private theorem box27923_3_gram28_checked : box27923_3_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box27923_3_gram28_run box27923_3_gram28_left_eq box27923_3_gram28_right_eq box27923_3_gram29_checked box27923_3_gram30_checked

private def box27923_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram27_right.bind (run row27923Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27923_3_gram31_run0 : Option (Grid 12) := box27923_3_gram31_run0Rows.map Grid.ofRows
private theorem box27923_3_gram31_run0_eq : (box27923_3_gram27_right.bind (run row27923Orientation.signs 1 0x3271)) = box27923_3_gram31_run0 := by decide +kernel

private theorem box27923_3_gram31_run : box27923_3_gram27_right.bind (run row27923Orientation.signs 1 0x3271) = box27923_3_gram31_run0 :=
  box27923_3_gram31_run0_eq

def box27923_3_gram31 : Tree 12 := .close 1 0x3271
private theorem box27923_3_gram31_checked : box27923_3_gram31.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box27923_3_gram31_run (by decide +kernel)

def box27923_3_gram27 : Tree 12 := .split 3 0x547143715271 3 7 (127655233593023) box27923_3_gram28 box27923_3_gram31
private theorem box27923_3_gram27_checked : box27923_3_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27923_3_gram27_run box27923_3_gram27_left_eq box27923_3_gram27_right_eq box27923_3_gram28_checked box27923_3_gram31_checked

def box27923_3_gram25 : Tree 12 := .split 20 0x32107032428121303210213032102130321095722130321092838273732121303210213082713271 1 7 (-79618204594615) box27923_3_gram26 box27923_3_gram27
private theorem box27923_3_gram25_checked : box27923_3_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27923_3_gram25_run box27923_3_gram25_left_eq box27923_3_gram25_right_eq box27923_3_gram26_checked box27923_3_gram27_checked

private def box27923_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram24_right.bind (run row27923Orientation.signs 32 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b9826352813285718471547143718271527132714051732153215021435021306320321071549283b25350436052813254714371827152713271532150212130321071545043813254714371827152713271213032107154813254718271327121303210715454713271213032107154547132712130715454713271854171545471))).map Grid.toRows)
private def box27923_3_gram32_run0 : Option (Grid 12) := box27923_3_gram32_run0Rows.map Grid.ofRows
private theorem box27923_3_gram32_run0_eq : (box27923_3_gram24_right.bind (run row27923Orientation.signs 32 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b9826352813285718471547143718271527132714051732153215021435021306320321071549283b25350436052813254714371827152713271532150212130321071545043813254714371827152713271213032107154813254718271327121303210715454713271213032107154547132712130715454713271854171545471)) = box27923_3_gram32_run0 := by decide +kernel

private def box27923_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram32_run0.bind (run row27923Orientation.signs 32 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b9826352813285718471547143718271527132714051732153215021435021306320321071549283b253504360528132547143718271527132715321502121303210))).map Grid.toRows)
private def box27923_3_gram32_run32 : Option (Grid 12) := box27923_3_gram32_run32Rows.map Grid.ofRows
private theorem box27923_3_gram32_run32_eq : (box27923_3_gram32_run0.bind (run row27923Orientation.signs 32 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b9826352813285718471547143718271527132714051732153215021435021306320321071549283b253504360528132547143718271527132715321502121303210)) = box27923_3_gram32_run32 := by decide +kernel

private def box27923_3_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram32_run32.bind (run row27923Orientation.signs 32 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b982))).map Grid.toRows)
private def box27923_3_gram32_run64 : Option (Grid 12) := box27923_3_gram32_run64Rows.map Grid.ofRows
private theorem box27923_3_gram32_run64_eq : (box27923_3_gram32_run32.bind (run row27923Orientation.signs 32 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b982)) = box27923_3_gram32_run64 := by decide +kernel

private def box27923_3_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram32_run64.bind (run row27923Orientation.signs 32 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453))).map Grid.toRows)
private def box27923_3_gram32_run96 : Option (Grid 12) := box27923_3_gram32_run96Rows.map Grid.ofRows
private theorem box27923_3_gram32_run96_eq : (box27923_3_gram32_run64.bind (run row27923Orientation.signs 32 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453)) = box27923_3_gram32_run96 := by decide +kernel

private def box27923_3_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram32_run96.bind (run row27923Orientation.signs 5 0xb6536543b36263524371))).map Grid.toRows)
private def box27923_3_gram32_run128 : Option (Grid 12) := box27923_3_gram32_run128Rows.map Grid.ofRows
private theorem box27923_3_gram32_run128_eq : (box27923_3_gram32_run96.bind (run row27923Orientation.signs 5 0xb6536543b36263524371)) = box27923_3_gram32_run128 := by decide +kernel

private theorem box27923_3_gram32_run : box27923_3_gram24_right.bind (run row27923Orientation.signs 133 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b9826352813285718471547143718271527132714051732153215021435021306320321071549283b25350436052813254714371827152713271532150212130321071545043813254714371827152713271213032107154813254718271327121303210715454713271213032107154547132712130715454713271854171545471) = box27923_3_gram32_run128 :=
  run_from_eq row27923Orientation.signs 32 101 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b9826352813285718471547143718271527132714051732153215021435021306320321071549283b25350436052813254714371827152713271532150212130321071545043813254714371827152713271213032107154813254718271327121303210715454713271213032107154547132712130715454713271854171545471 box27923_3_gram32_run0_eq (run_from_eq row27923Orientation.signs 32 69 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b9826352813285718471547143718271527132714051732153215021435021306320321071549283b253504360528132547143718271527132715321502121303210 box27923_3_gram32_run32_eq (run_from_eq row27923Orientation.signs 32 37 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b982 box27923_3_gram32_run64_eq (run_from_eq row27923Orientation.signs 32 5 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453 box27923_3_gram32_run96_eq (box27923_3_gram32_run128_eq))))

def box27923_3_gram32 : Tree 12 := .close 133 0xb6536543b36263524371527153212130321064a932b694a6639596a465b364b39562965263529571948043502130321064a995b894b8b475715465b3978395839283918391739653b453b2538043b98263528132857184715471437182715271327140517321532150219480965043502130321095b8715465b3978395839283b2538043504365b2b9826352813285718471547143718271527132714051732153215021435021306320321071549283b25350436052813254714371827152713271532150212130321071545043813254714371827152713271213032107154813254718271327121303210715454713271213032107154547132712130715454713271854171545471
private theorem box27923_3_gram32_checked : box27923_3_gram32.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27923_3_gram32_run (by decide +kernel)

def box27923_3_gram24 : Tree 12 := .split 1 0xb753 1 7 (-63937605559043) box27923_3_gram25 box27923_3_gram32
theorem box27923_3_gram24_checked : box27923_3_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_3_gram24_run box27923_3_gram24_left_eq box27923_3_gram24_right_eq box27923_3_gram25_checked box27923_3_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
