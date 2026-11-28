module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04.Bounds

/-! # Gram checks for row 27919 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_4_gram62_run : box27919_4_gram26_right.bind (run row27919Orientation.signs 0 0x0) = box27919_4_gram26_right :=
  run_from_zero row27919Orientation.signs 0 box27919_4_gram26_right

private def box27919_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram26_right 0 0 1 7 (-88303735957386) false).map Grid.toRows)
private def box27919_4_gram62_left : Option (Grid 12) := box27919_4_gram62_leftRows.map Grid.ofRows
private theorem box27919_4_gram62_left_eq : splitChild? row27919Orientation.signs box27919_4_gram26_right 0 0 1 7 (-88303735957386) false = box27919_4_gram62_left := by decide +kernel

private def box27919_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram26_right 0 0 1 7 (-88303735957386) true).map Grid.toRows)
private def box27919_4_gram62_right : Option (Grid 12) := box27919_4_gram62_rightRows.map Grid.ofRows
private theorem box27919_4_gram62_right_eq : splitChild? row27919Orientation.signs box27919_4_gram26_right 0 0 1 7 (-88303735957386) true = box27919_4_gram62_right := by decide +kernel

private def box27919_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram62_left.bind (run row27919Orientation.signs 4 0x5021213054713271))).map Grid.toRows)
private def box27919_4_gram63_run0 : Option (Grid 12) := box27919_4_gram63_run0Rows.map Grid.ofRows
private theorem box27919_4_gram63_run0_eq : (box27919_4_gram62_left.bind (run row27919Orientation.signs 4 0x5021213054713271)) = box27919_4_gram63_run0 := by decide +kernel

private theorem box27919_4_gram63_run : box27919_4_gram62_left.bind (run row27919Orientation.signs 4 0x5021213054713271) = box27919_4_gram63_run0 :=
  box27919_4_gram63_run0_eq

private def box27919_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram63_run0 0 0 3 7 (88303735957384) false).map Grid.toRows)
private def box27919_4_gram63_left : Option (Grid 12) := box27919_4_gram63_leftRows.map Grid.ofRows
private theorem box27919_4_gram63_left_eq : splitChild? row27919Orientation.signs box27919_4_gram63_run0 0 0 3 7 (88303735957384) false = box27919_4_gram63_left := by decide +kernel

private def box27919_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram63_run0 0 0 3 7 (88303735957384) true).map Grid.toRows)
private def box27919_4_gram63_right : Option (Grid 12) := box27919_4_gram63_rightRows.map Grid.ofRows
private theorem box27919_4_gram63_right_eq : splitChild? row27919Orientation.signs box27919_4_gram63_run0 0 0 3 7 (88303735957384) true = box27919_4_gram63_right := by decide +kernel

private def box27919_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram63_left.bind (run row27919Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27919_4_gram64_run0 : Option (Grid 12) := box27919_4_gram64_run0Rows.map Grid.ofRows
private theorem box27919_4_gram64_run0_eq : (box27919_4_gram63_left.bind (run row27919Orientation.signs 1 0x4350)) = box27919_4_gram64_run0 := by decide +kernel

private theorem box27919_4_gram64_run : box27919_4_gram63_left.bind (run row27919Orientation.signs 1 0x4350) = box27919_4_gram64_run0 :=
  box27919_4_gram64_run0_eq

private def box27919_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram64_run0 0 0 1 7 (-100036868628965) false).map Grid.toRows)
private def box27919_4_gram64_left : Option (Grid 12) := box27919_4_gram64_leftRows.map Grid.ofRows
private theorem box27919_4_gram64_left_eq : splitChild? row27919Orientation.signs box27919_4_gram64_run0 0 0 1 7 (-100036868628965) false = box27919_4_gram64_left := by decide +kernel

private def box27919_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram64_run0 0 0 1 7 (-100036868628965) true).map Grid.toRows)
private def box27919_4_gram64_right : Option (Grid 12) := box27919_4_gram64_rightRows.map Grid.ofRows
private theorem box27919_4_gram64_right_eq : splitChild? row27919Orientation.signs box27919_4_gram64_run0 0 0 1 7 (-100036868628965) true = box27919_4_gram64_right := by decide +kernel

private def box27919_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram64_left.bind (run row27919Orientation.signs 20 0x9152984032108073925321303210403150219450435021303210b175b78154714371827132717031))).map Grid.toRows)
private def box27919_4_gram65_run0 : Option (Grid 12) := box27919_4_gram65_run0Rows.map Grid.ofRows
private theorem box27919_4_gram65_run0_eq : (box27919_4_gram64_left.bind (run row27919Orientation.signs 20 0x9152984032108073925321303210403150219450435021303210b175b78154714371827132717031)) = box27919_4_gram65_run0 := by decide +kernel

private theorem box27919_4_gram65_run : box27919_4_gram64_left.bind (run row27919Orientation.signs 20 0x9152984032108073925321303210403150219450435021303210b175b78154714371827132717031) = box27919_4_gram65_run0 :=
  box27919_4_gram65_run0_eq

private def box27919_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram65_run0 0 0 3 7 (76570603285805) false).map Grid.toRows)
private def box27919_4_gram65_left : Option (Grid 12) := box27919_4_gram65_leftRows.map Grid.ofRows
private theorem box27919_4_gram65_left_eq : splitChild? row27919Orientation.signs box27919_4_gram65_run0 0 0 3 7 (76570603285805) false = box27919_4_gram65_left := by decide +kernel

private def box27919_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram65_run0 0 0 3 7 (76570603285805) true).map Grid.toRows)
private def box27919_4_gram65_right : Option (Grid 12) := box27919_4_gram65_rightRows.map Grid.ofRows
private theorem box27919_4_gram65_right_eq : splitChild? row27919Orientation.signs box27919_4_gram65_run0 0 0 3 7 (76570603285805) true = box27919_4_gram65_right := by decide +kernel

private def box27919_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram65_left.bind (run row27919Orientation.signs 31 0xa532a590a395a095a543a062a031a395a2959253a543a5415287a394a1946084857391739073975394538471854153414031978382738173807343717031))).map Grid.toRows)
private def box27919_4_gram66_run0 : Option (Grid 12) := box27919_4_gram66_run0Rows.map Grid.ofRows
private theorem box27919_4_gram66_run0_eq : (box27919_4_gram65_left.bind (run row27919Orientation.signs 31 0xa532a590a395a095a543a062a031a395a2959253a543a5415287a394a1946084857391739073975394538471854153414031978382738173807343717031)) = box27919_4_gram66_run0 := by decide +kernel

private theorem box27919_4_gram66_run : box27919_4_gram65_left.bind (run row27919Orientation.signs 31 0xa532a590a395a095a543a062a031a395a2959253a543a5415287a394a1946084857391739073975394538471854153414031978382738173807343717031) = box27919_4_gram66_run0 :=
  box27919_4_gram66_run0_eq

def box27919_4_gram66 : Tree 12 := .close 31 0xa532a590a395a095a543a062a031a395a2959253a543a5415287a394a1946084857391739073975394538471854153414031978382738173807343717031
private theorem box27919_4_gram66_checked : box27919_4_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram65_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram66_run (by decide +kernel)

private def box27919_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram65_right.bind (run row27919Orientation.signs 32 0x91a4a192913292b694539253b281527121309620321092b6608496839873827390738073975392536352b15281327032b2818471532121306320321060848273813252714031213032109783827321738073437132717031))).map Grid.toRows)
private def box27919_4_gram67_run0 : Option (Grid 12) := box27919_4_gram67_run0Rows.map Grid.ofRows
private theorem box27919_4_gram67_run0_eq : (box27919_4_gram65_right.bind (run row27919Orientation.signs 32 0x91a4a192913292b694539253b281527121309620321092b6608496839873827390738073975392536352b15281327032b2818471532121306320321060848273813252714031213032109783827321738073437132717031)) = box27919_4_gram67_run0 := by decide +kernel

private def box27919_4_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram67_run0.bind (run row27919Orientation.signs 12 0x91a4a192913292b694539253b281527121309620321092b6))).map Grid.toRows)
private def box27919_4_gram67_run32 : Option (Grid 12) := box27919_4_gram67_run32Rows.map Grid.ofRows
private theorem box27919_4_gram67_run32_eq : (box27919_4_gram67_run0.bind (run row27919Orientation.signs 12 0x91a4a192913292b694539253b281527121309620321092b6)) = box27919_4_gram67_run32 := by decide +kernel

private theorem box27919_4_gram67_run : box27919_4_gram65_right.bind (run row27919Orientation.signs 44 0x91a4a192913292b694539253b281527121309620321092b6608496839873827390738073975392536352b15281327032b2818471532121306320321060848273813252714031213032109783827321738073437132717031) = box27919_4_gram67_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x91a4a192913292b694539253b281527121309620321092b6608496839873827390738073975392536352b15281327032b2818471532121306320321060848273813252714031213032109783827321738073437132717031 box27919_4_gram67_run0_eq (box27919_4_gram67_run32_eq)

def box27919_4_gram67 : Tree 12 := .close 44 0x91a4a192913292b694539253b281527121309620321092b6608496839873827390738073975392536352b15281327032b2818471532121306320321060848273813252714031213032109783827321738073437132717031
private theorem box27919_4_gram67_checked : box27919_4_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram67_run (by decide +kernel)

def box27919_4_gram65 : Tree 12 := .split 20 0x9152984032108073925321303210403150219450435021303210b175b78154714371827132717031 3 7 (76570603285805) box27919_4_gram66 box27919_4_gram67
private theorem box27919_4_gram65_checked : box27919_4_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram65_run box27919_4_gram65_left_eq box27919_4_gram65_right_eq box27919_4_gram66_checked box27919_4_gram67_checked

private def box27919_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram64_right.bind (run row27919Orientation.signs 2 0x97835471))).map Grid.toRows)
private def box27919_4_gram68_run0 : Option (Grid 12) := box27919_4_gram68_run0Rows.map Grid.ofRows
private theorem box27919_4_gram68_run0_eq : (box27919_4_gram64_right.bind (run row27919Orientation.signs 2 0x97835471)) = box27919_4_gram68_run0 := by decide +kernel

private theorem box27919_4_gram68_run : box27919_4_gram64_right.bind (run row27919Orientation.signs 2 0x97835471) = box27919_4_gram68_run0 :=
  box27919_4_gram68_run0_eq

private def box27919_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram68_run0 0 0 3 7 (76570603285805) false).map Grid.toRows)
private def box27919_4_gram68_left : Option (Grid 12) := box27919_4_gram68_leftRows.map Grid.ofRows
private theorem box27919_4_gram68_left_eq : splitChild? row27919Orientation.signs box27919_4_gram68_run0 0 0 3 7 (76570603285805) false = box27919_4_gram68_left := by decide +kernel

private def box27919_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram68_run0 0 0 3 7 (76570603285805) true).map Grid.toRows)
private def box27919_4_gram68_right : Option (Grid 12) := box27919_4_gram68_rightRows.map Grid.ofRows
private theorem box27919_4_gram68_right_eq : splitChild? row27919Orientation.signs box27919_4_gram68_run0 0 0 3 7 (76570603285805) true = box27919_4_gram68_right := by decide +kernel

private def box27919_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram68_left.bind (run row27919Orientation.signs 32 0xa593a352a532a590a540a395a253a543a043a062a352a395a253a053a543a031a395a574a791a394a19460845273917390739753945384715341403132708173807343717031))).map Grid.toRows)
private def box27919_4_gram69_run0 : Option (Grid 12) := box27919_4_gram69_run0Rows.map Grid.ofRows
private theorem box27919_4_gram69_run0_eq : (box27919_4_gram68_left.bind (run row27919Orientation.signs 32 0xa593a352a532a590a540a395a253a543a043a062a352a395a253a053a543a031a395a574a791a394a19460845273917390739753945384715341403132708173807343717031)) = box27919_4_gram69_run0 := by decide +kernel

private def box27919_4_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram69_run0.bind (run row27919Orientation.signs 3 0xa593a352a532))).map Grid.toRows)
private def box27919_4_gram69_run32 : Option (Grid 12) := box27919_4_gram69_run32Rows.map Grid.ofRows
private theorem box27919_4_gram69_run32_eq : (box27919_4_gram69_run0.bind (run row27919Orientation.signs 3 0xa593a352a532)) = box27919_4_gram69_run32 := by decide +kernel

private theorem box27919_4_gram69_run : box27919_4_gram68_left.bind (run row27919Orientation.signs 35 0xa593a352a532a590a540a395a253a543a043a062a352a395a253a053a543a031a395a574a791a394a19460845273917390739753945384715341403132708173807343717031) = box27919_4_gram69_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0xa593a352a532a590a540a395a253a543a043a062a352a395a253a053a543a031a395a574a791a394a19460845273917390739753945384715341403132708173807343717031 box27919_4_gram69_run0_eq (box27919_4_gram69_run32_eq)

def box27919_4_gram69 : Tree 12 := .close 35 0xa593a352a532a590a540a395a253a543a043a062a352a395a253a053a543a031a395a574a791a394a19460845273917390739753945384715341403132708173807343717031
private theorem box27919_4_gram69_checked : box27919_4_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram69_run (by decide +kernel)

private def box27919_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram68_right.bind (run row27919Orientation.signs 9 0x321021303210213032102130534143713271))).map Grid.toRows)
private def box27919_4_gram70_run0 : Option (Grid 12) := box27919_4_gram70_run0Rows.map Grid.ofRows
private theorem box27919_4_gram70_run0_eq : (box27919_4_gram68_right.bind (run row27919Orientation.signs 9 0x321021303210213032102130534143713271)) = box27919_4_gram70_run0 := by decide +kernel

private theorem box27919_4_gram70_run : box27919_4_gram68_right.bind (run row27919Orientation.signs 9 0x321021303210213032102130534143713271) = box27919_4_gram70_run0 :=
  box27919_4_gram70_run0_eq

private def box27919_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram70_run0 0 0 1 7 (-94170302293176) false).map Grid.toRows)
private def box27919_4_gram70_left : Option (Grid 12) := box27919_4_gram70_leftRows.map Grid.ofRows
private theorem box27919_4_gram70_left_eq : splitChild? row27919Orientation.signs box27919_4_gram70_run0 0 0 1 7 (-94170302293176) false = box27919_4_gram70_left := by decide +kernel

private def box27919_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram70_run0 0 0 1 7 (-94170302293176) true).map Grid.toRows)
private def box27919_4_gram70_right : Option (Grid 12) := box27919_4_gram70_rightRows.map Grid.ofRows
private theorem box27919_4_gram70_right_eq : splitChild? row27919Orientation.signs box27919_4_gram70_run0 0 0 1 7 (-94170302293176) true = box27919_4_gram70_right := by decide +kernel

private def box27919_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram70_left.bind (run row27919Orientation.signs 28 0xa053a543a592a062a53252715021213092a5a395a295608450739253a543847153414031a394a57481738073945354714371527132717031))).map Grid.toRows)
private def box27919_4_gram71_run0 : Option (Grid 12) := box27919_4_gram71_run0Rows.map Grid.ofRows
private theorem box27919_4_gram71_run0_eq : (box27919_4_gram70_left.bind (run row27919Orientation.signs 28 0xa053a543a592a062a53252715021213092a5a395a295608450739253a543847153414031a394a57481738073945354714371527132717031)) = box27919_4_gram71_run0 := by decide +kernel

private theorem box27919_4_gram71_run : box27919_4_gram70_left.bind (run row27919Orientation.signs 28 0xa053a543a592a062a53252715021213092a5a395a295608450739253a543847153414031a394a57481738073945354714371527132717031) = box27919_4_gram71_run0 :=
  box27919_4_gram71_run0_eq

def box27919_4_gram71 : Tree 12 := .close 28 0xa053a543a592a062a53252715021213092a5a395a295608450739253a543847153414031a394a57481738073945354714371527132717031
private theorem box27919_4_gram71_checked : box27919_4_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram71_run (by decide +kernel)

private def box27919_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram70_right.bind (run row27919Orientation.signs 30 0xa09550a3a543a592a062a53292a5a395a2956084527390739253a5438471a54153414031a394a1949173817380739753945354715371437152717031))).map Grid.toRows)
private def box27919_4_gram72_run0 : Option (Grid 12) := box27919_4_gram72_run0Rows.map Grid.ofRows
private theorem box27919_4_gram72_run0_eq : (box27919_4_gram70_right.bind (run row27919Orientation.signs 30 0xa09550a3a543a592a062a53292a5a395a2956084527390739253a5438471a54153414031a394a1949173817380739753945354715371437152717031)) = box27919_4_gram72_run0 := by decide +kernel

private theorem box27919_4_gram72_run : box27919_4_gram70_right.bind (run row27919Orientation.signs 30 0xa09550a3a543a592a062a53292a5a395a2956084527390739253a5438471a54153414031a394a1949173817380739753945354715371437152717031) = box27919_4_gram72_run0 :=
  box27919_4_gram72_run0_eq

def box27919_4_gram72 : Tree 12 := .close 30 0xa09550a3a543a592a062a53292a5a395a2956084527390739253a5438471a54153414031a394a1949173817380739753945354715371437152717031
private theorem box27919_4_gram72_checked : box27919_4_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram72_run (by decide +kernel)

def box27919_4_gram70 : Tree 12 := .split 9 0x321021303210213032102130534143713271 1 7 (-94170302293176) box27919_4_gram71 box27919_4_gram72
private theorem box27919_4_gram70_checked : box27919_4_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram68_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram70_run box27919_4_gram70_left_eq box27919_4_gram70_right_eq box27919_4_gram71_checked box27919_4_gram72_checked

def box27919_4_gram68 : Tree 12 := .split 2 0x97835471 3 7 (76570603285805) box27919_4_gram69 box27919_4_gram70
private theorem box27919_4_gram68_checked : box27919_4_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram64_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram68_run box27919_4_gram68_left_eq box27919_4_gram68_right_eq box27919_4_gram69_checked box27919_4_gram70_checked

def box27919_4_gram64 : Tree 12 := .split 1 0x4350 1 7 (-100036868628965) box27919_4_gram65 box27919_4_gram68
private theorem box27919_4_gram64_checked : box27919_4_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram63_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram64_run box27919_4_gram64_left_eq box27919_4_gram64_right_eq box27919_4_gram65_checked box27919_4_gram68_checked

private def box27919_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram63_right.bind (run row27919Orientation.signs 7 0x3210213032102130321021303271))).map Grid.toRows)
private def box27919_4_gram73_run0 : Option (Grid 12) := box27919_4_gram73_run0Rows.map Grid.ofRows
private theorem box27919_4_gram73_run0_eq : (box27919_4_gram63_right.bind (run row27919Orientation.signs 7 0x3210213032102130321021303271)) = box27919_4_gram73_run0 := by decide +kernel

private theorem box27919_4_gram73_run : box27919_4_gram63_right.bind (run row27919Orientation.signs 7 0x3210213032102130321021303271) = box27919_4_gram73_run0 :=
  box27919_4_gram73_run0_eq

private def box27919_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram73_run0 0 0 3 7 (100036868628963) false).map Grid.toRows)
private def box27919_4_gram73_left : Option (Grid 12) := box27919_4_gram73_leftRows.map Grid.ofRows
private theorem box27919_4_gram73_left_eq : splitChild? row27919Orientation.signs box27919_4_gram73_run0 0 0 3 7 (100036868628963) false = box27919_4_gram73_left := by decide +kernel

private def box27919_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram73_run0 0 0 3 7 (100036868628963) true).map Grid.toRows)
private def box27919_4_gram73_right : Option (Grid 12) := box27919_4_gram73_rightRows.map Grid.ofRows
private theorem box27919_4_gram73_right_eq : splitChild? row27919Orientation.signs box27919_4_gram73_run0 0 0 3 7 (100036868628963) true = box27919_4_gram73_right := by decide +kernel

private def box27919_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram73_left.bind (run row27919Orientation.signs 11 0x21b661826152b281b17565828132b781857382738521))).map Grid.toRows)
private def box27919_4_gram74_run0 : Option (Grid 12) := box27919_4_gram74_run0Rows.map Grid.ofRows
private theorem box27919_4_gram74_run0_eq : (box27919_4_gram73_left.bind (run row27919Orientation.signs 11 0x21b661826152b281b17565828132b781857382738521)) = box27919_4_gram74_run0 := by decide +kernel

private theorem box27919_4_gram74_run : box27919_4_gram73_left.bind (run row27919Orientation.signs 11 0x21b661826152b281b17565828132b781857382738521) = box27919_4_gram74_run0 :=
  box27919_4_gram74_run0_eq

def box27919_4_gram74 : Tree 12 := .close 11 0x21b661826152b281b17565828132b781857382738521
private theorem box27919_4_gram74_checked : box27919_4_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram73_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram74_run (by decide +kernel)

private def box27919_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram73_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_4_gram75_run0 : Option (Grid 12) := box27919_4_gram75_run0Rows.map Grid.ofRows
private theorem box27919_4_gram75_run0_eq : (box27919_4_gram73_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_4_gram75_run0 := by decide +kernel

private theorem box27919_4_gram75_run : box27919_4_gram73_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_4_gram75_run0 :=
  box27919_4_gram75_run0_eq

def box27919_4_gram75 : Tree 12 := .close 3 0x321021733271
private theorem box27919_4_gram75_checked : box27919_4_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram73_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram75_run (by decide +kernel)

def box27919_4_gram73 : Tree 12 := .split 7 0x3210213032102130321021303271 3 7 (100036868628963) box27919_4_gram74 box27919_4_gram75
private theorem box27919_4_gram73_checked : box27919_4_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram63_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram73_run box27919_4_gram73_left_eq box27919_4_gram73_right_eq box27919_4_gram74_checked box27919_4_gram75_checked

def box27919_4_gram63 : Tree 12 := .split 4 0x5021213054713271 3 7 (88303735957384) box27919_4_gram64 box27919_4_gram73
private theorem box27919_4_gram63_checked : box27919_4_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram62_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram63_run box27919_4_gram63_left_eq box27919_4_gram63_right_eq box27919_4_gram64_checked box27919_4_gram73_checked

private def box27919_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram62_right.bind (run row27919Orientation.signs 3 0x985385415471))).map Grid.toRows)
private def box27919_4_gram76_run0 : Option (Grid 12) := box27919_4_gram76_run0Rows.map Grid.ofRows
private theorem box27919_4_gram76_run0_eq : (box27919_4_gram62_right.bind (run row27919Orientation.signs 3 0x985385415471)) = box27919_4_gram76_run0 := by decide +kernel

private theorem box27919_4_gram76_run : box27919_4_gram62_right.bind (run row27919Orientation.signs 3 0x985385415471) = box27919_4_gram76_run0 :=
  box27919_4_gram76_run0_eq

private def box27919_4_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram76_run0 0 0 3 7 (88303735957384) false).map Grid.toRows)
private def box27919_4_gram76_left : Option (Grid 12) := box27919_4_gram76_leftRows.map Grid.ofRows
private theorem box27919_4_gram76_left_eq : splitChild? row27919Orientation.signs box27919_4_gram76_run0 0 0 3 7 (88303735957384) false = box27919_4_gram76_left := by decide +kernel

private def box27919_4_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram76_run0 0 0 3 7 (88303735957384) true).map Grid.toRows)
private def box27919_4_gram76_right : Option (Grid 12) := box27919_4_gram76_rightRows.map Grid.ofRows
private theorem box27919_4_gram76_right_eq : splitChild? row27919Orientation.signs box27919_4_gram76_run0 0 0 3 7 (88303735957384) true = box27919_4_gram76_right := by decide +kernel

private def box27919_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram76_left.bind (run row27919Orientation.signs 2 0x43755371))).map Grid.toRows)
private def box27919_4_gram77_run0 : Option (Grid 12) := box27919_4_gram77_run0Rows.map Grid.ofRows
private theorem box27919_4_gram77_run0_eq : (box27919_4_gram76_left.bind (run row27919Orientation.signs 2 0x43755371)) = box27919_4_gram77_run0 := by decide +kernel

private theorem box27919_4_gram77_run : box27919_4_gram76_left.bind (run row27919Orientation.signs 2 0x43755371) = box27919_4_gram77_run0 :=
  box27919_4_gram77_run0_eq

private def box27919_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram77_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27919_4_gram77_left : Option (Grid 12) := box27919_4_gram77_leftRows.map Grid.ofRows
private theorem box27919_4_gram77_left_eq : splitChild? row27919Orientation.signs box27919_4_gram77_run0 0 0 1 7 (-76570603285807) false = box27919_4_gram77_left := by decide +kernel

private def box27919_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram77_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27919_4_gram77_right : Option (Grid 12) := box27919_4_gram77_rightRows.map Grid.ofRows
private theorem box27919_4_gram77_right_eq : splitChild? row27919Orientation.signs box27919_4_gram77_run0 0 0 1 7 (-76570603285807) true = box27919_4_gram77_right := by decide +kernel

private def box27919_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram77_left.bind (run row27919Orientation.signs 10 0x9840978384715341403181738073547143717031))).map Grid.toRows)
private def box27919_4_gram78_run0 : Option (Grid 12) := box27919_4_gram78_run0Rows.map Grid.ofRows
private theorem box27919_4_gram78_run0_eq : (box27919_4_gram77_left.bind (run row27919Orientation.signs 10 0x9840978384715341403181738073547143717031)) = box27919_4_gram78_run0 := by decide +kernel

private theorem box27919_4_gram78_run : box27919_4_gram77_left.bind (run row27919Orientation.signs 10 0x9840978384715341403181738073547143717031) = box27919_4_gram78_run0 :=
  box27919_4_gram78_run0_eq

private def box27919_4_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram78_run0 0 0 3 7 (76570603285805) false).map Grid.toRows)
private def box27919_4_gram78_left : Option (Grid 12) := box27919_4_gram78_leftRows.map Grid.ofRows
private theorem box27919_4_gram78_left_eq : splitChild? row27919Orientation.signs box27919_4_gram78_run0 0 0 3 7 (76570603285805) false = box27919_4_gram78_left := by decide +kernel

private def box27919_4_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram78_run0 0 0 3 7 (76570603285805) true).map Grid.toRows)
private def box27919_4_gram78_right : Option (Grid 12) := box27919_4_gram78_rightRows.map Grid.ofRows
private theorem box27919_4_gram78_right_eq : splitChild? row27919Orientation.signs box27919_4_gram78_run0 0 0 3 7 (76570603285805) true = box27919_4_gram78_right := by decide +kernel

private def box27919_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram78_left.bind (run row27919Orientation.signs 15 0xa352a574a791a19452739173975394535341403132704253437170313270))).map Grid.toRows)
private def box27919_4_gram79_run0 : Option (Grid 12) := box27919_4_gram79_run0Rows.map Grid.ofRows
private theorem box27919_4_gram79_run0_eq : (box27919_4_gram78_left.bind (run row27919Orientation.signs 15 0xa352a574a791a19452739173975394535341403132704253437170313270)) = box27919_4_gram79_run0 := by decide +kernel

private theorem box27919_4_gram79_run : box27919_4_gram78_left.bind (run row27919Orientation.signs 15 0xa352a574a791a19452739173975394535341403132704253437170313270) = box27919_4_gram79_run0 :=
  box27919_4_gram79_run0_eq

private def box27919_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram79_run0 0 0 1 7 (-82437169621597) false).map Grid.toRows)
private def box27919_4_gram79_left : Option (Grid 12) := box27919_4_gram79_leftRows.map Grid.ofRows
private theorem box27919_4_gram79_left_eq : splitChild? row27919Orientation.signs box27919_4_gram79_run0 0 0 1 7 (-82437169621597) false = box27919_4_gram79_left := by decide +kernel

private def box27919_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram79_run0 0 0 1 7 (-82437169621597) true).map Grid.toRows)
private def box27919_4_gram79_right : Option (Grid 12) := box27919_4_gram79_rightRows.map Grid.ofRows
private theorem box27919_4_gram79_right_eq : splitChild? row27919Orientation.signs box27919_4_gram79_run0 0 0 1 7 (-82437169621597) true = box27919_4_gram79_right := by decide +kernel

private def box27919_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram79_left.bind (run row27919Orientation.signs 25 0x217552a4a574a274a754a793a593a753a543a3524271534142703270a395a394a574527321739453a5435471437132717031))).map Grid.toRows)
private def box27919_4_gram80_run0 : Option (Grid 12) := box27919_4_gram80_run0Rows.map Grid.ofRows
private theorem box27919_4_gram80_run0_eq : (box27919_4_gram79_left.bind (run row27919Orientation.signs 25 0x217552a4a574a274a754a793a593a753a543a3524271534142703270a395a394a574527321739453a5435471437132717031)) = box27919_4_gram80_run0 := by decide +kernel

private theorem box27919_4_gram80_run : box27919_4_gram79_left.bind (run row27919Orientation.signs 25 0x217552a4a574a274a754a793a593a753a543a3524271534142703270a395a394a574527321739453a5435471437132717031) = box27919_4_gram80_run0 :=
  box27919_4_gram80_run0_eq

def box27919_4_gram80 : Tree 12 := .close 25 0x217552a4a574a274a754a793a593a753a543a3524271534142703270a395a394a574527321739453a5435471437132717031
private theorem box27919_4_gram80_checked : box27919_4_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram79_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram80_run (by decide +kernel)

private def box27919_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram79_right.bind (run row27919Orientation.signs 20 0x52a4a574a274a754a793a593a3525341423142703270a394a5749453a253a543a791547143717031))).map Grid.toRows)
private def box27919_4_gram81_run0 : Option (Grid 12) := box27919_4_gram81_run0Rows.map Grid.ofRows
private theorem box27919_4_gram81_run0_eq : (box27919_4_gram79_right.bind (run row27919Orientation.signs 20 0x52a4a574a274a754a793a593a3525341423142703270a394a5749453a253a543a791547143717031)) = box27919_4_gram81_run0 := by decide +kernel

private theorem box27919_4_gram81_run : box27919_4_gram79_right.bind (run row27919Orientation.signs 20 0x52a4a574a274a754a793a593a3525341423142703270a394a5749453a253a543a791547143717031) = box27919_4_gram81_run0 :=
  box27919_4_gram81_run0_eq

def box27919_4_gram81 : Tree 12 := .close 20 0x52a4a574a274a754a793a593a3525341423142703270a394a5749453a253a543a791547143717031
private theorem box27919_4_gram81_checked : box27919_4_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram79_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram81_run (by decide +kernel)

def box27919_4_gram79 : Tree 12 := .split 15 0xa352a574a791a19452739173975394535341403132704253437170313270 1 7 (-82437169621597) box27919_4_gram80 box27919_4_gram81
private theorem box27919_4_gram79_checked : box27919_4_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram78_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram79_run box27919_4_gram79_left_eq box27919_4_gram79_right_eq box27919_4_gram80_checked box27919_4_gram81_checked

private def box27919_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram78_right.bind (run row27919Orientation.signs 5 0x97839873975342533270))).map Grid.toRows)
private def box27919_4_gram82_run0 : Option (Grid 12) := box27919_4_gram82_run0Rows.map Grid.ofRows
private theorem box27919_4_gram82_run0_eq : (box27919_4_gram78_right.bind (run row27919Orientation.signs 5 0x97839873975342533270)) = box27919_4_gram82_run0 := by decide +kernel

private theorem box27919_4_gram82_run : box27919_4_gram78_right.bind (run row27919Orientation.signs 5 0x97839873975342533270) = box27919_4_gram82_run0 :=
  box27919_4_gram82_run0_eq

private def box27919_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram82_run0 0 0 1 7 (-82437169621597) false).map Grid.toRows)
private def box27919_4_gram82_left : Option (Grid 12) := box27919_4_gram82_leftRows.map Grid.ofRows
private theorem box27919_4_gram82_left_eq : splitChild? row27919Orientation.signs box27919_4_gram82_run0 0 0 1 7 (-82437169621597) false = box27919_4_gram82_left := by decide +kernel

private def box27919_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram82_run0 0 0 1 7 (-82437169621597) true).map Grid.toRows)
private def box27919_4_gram82_right : Option (Grid 12) := box27919_4_gram82_rightRows.map Grid.ofRows
private theorem box27919_4_gram82_right_eq : splitChild? row27919Orientation.signs box27919_4_gram82_run0 0 0 1 7 (-82437169621597) true = box27919_4_gram82_right := by decide +kernel

private def box27919_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram82_left.bind (run row27919Orientation.signs 28 0x21a52175a174a75452a3a793a593a753a543a352a395a5745273a543a791a541534132702130a394a1949173945354715371437132717031))).map Grid.toRows)
private def box27919_4_gram83_run0 : Option (Grid 12) := box27919_4_gram83_run0Rows.map Grid.ofRows
private theorem box27919_4_gram83_run0_eq : (box27919_4_gram82_left.bind (run row27919Orientation.signs 28 0x21a52175a174a75452a3a793a593a753a543a352a395a5745273a543a791a541534132702130a394a1949173945354715371437132717031)) = box27919_4_gram83_run0 := by decide +kernel

private theorem box27919_4_gram83_run : box27919_4_gram82_left.bind (run row27919Orientation.signs 28 0x21a52175a174a75452a3a793a593a753a543a352a395a5745273a543a791a541534132702130a394a1949173945354715371437132717031) = box27919_4_gram83_run0 :=
  box27919_4_gram83_run0_eq

def box27919_4_gram83 : Tree 12 := .close 28 0x21a52175a174a75452a3a793a593a753a543a352a395a5745273a543a791a541534132702130a394a1949173945354715371437132717031
private theorem box27919_4_gram83_checked : box27919_4_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram82_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram83_run (by decide +kernel)

private def box27919_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram82_right.bind (run row27919Orientation.signs 24 0xa274a754a793a593a753a543a35242712180a395a57482735273a79153413270a1949173807394535471537143717031))).map Grid.toRows)
private def box27919_4_gram84_run0 : Option (Grid 12) := box27919_4_gram84_run0Rows.map Grid.ofRows
private theorem box27919_4_gram84_run0_eq : (box27919_4_gram82_right.bind (run row27919Orientation.signs 24 0xa274a754a793a593a753a543a35242712180a395a57482735273a79153413270a1949173807394535471537143717031)) = box27919_4_gram84_run0 := by decide +kernel

private theorem box27919_4_gram84_run : box27919_4_gram82_right.bind (run row27919Orientation.signs 24 0xa274a754a793a593a753a543a35242712180a395a57482735273a79153413270a1949173807394535471537143717031) = box27919_4_gram84_run0 :=
  box27919_4_gram84_run0_eq

def box27919_4_gram84 : Tree 12 := .close 24 0xa274a754a793a593a753a543a35242712180a395a57482735273a79153413270a1949173807394535471537143717031
private theorem box27919_4_gram84_checked : box27919_4_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram82_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram84_run (by decide +kernel)

def box27919_4_gram82 : Tree 12 := .split 5 0x97839873975342533270 1 7 (-82437169621597) box27919_4_gram83 box27919_4_gram84
private theorem box27919_4_gram82_checked : box27919_4_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram78_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram82_run box27919_4_gram82_left_eq box27919_4_gram82_right_eq box27919_4_gram83_checked box27919_4_gram84_checked

def box27919_4_gram78 : Tree 12 := .split 10 0x9840978384715341403181738073547143717031 3 7 (76570603285805) box27919_4_gram79 box27919_4_gram82
private theorem box27919_4_gram78_checked : box27919_4_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram77_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram78_run box27919_4_gram78_left_eq box27919_4_gram78_right_eq box27919_4_gram79_checked box27919_4_gram82_checked

private def box27919_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram77_right.bind (run row27919Orientation.signs 7 0x9173975353419783817343717031))).map Grid.toRows)
private def box27919_4_gram85_run0 : Option (Grid 12) := box27919_4_gram85_run0Rows.map Grid.ofRows
private theorem box27919_4_gram85_run0_eq : (box27919_4_gram77_right.bind (run row27919Orientation.signs 7 0x9173975353419783817343717031)) = box27919_4_gram85_run0 := by decide +kernel

private theorem box27919_4_gram85_run : box27919_4_gram77_right.bind (run row27919Orientation.signs 7 0x9173975353419783817343717031) = box27919_4_gram85_run0 :=
  box27919_4_gram85_run0_eq

private def box27919_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram85_run0 0 0 3 7 (76570603285805) false).map Grid.toRows)
private def box27919_4_gram85_left : Option (Grid 12) := box27919_4_gram85_leftRows.map Grid.ofRows
private theorem box27919_4_gram85_left_eq : splitChild? row27919Orientation.signs box27919_4_gram85_run0 0 0 3 7 (76570603285805) false = box27919_4_gram85_left := by decide +kernel

private def box27919_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram85_run0 0 0 3 7 (76570603285805) true).map Grid.toRows)
private def box27919_4_gram85_right : Option (Grid 12) := box27919_4_gram85_rightRows.map Grid.ofRows
private theorem box27919_4_gram85_right_eq : splitChild? row27919Orientation.signs box27919_4_gram85_run0 0 0 3 7 (76570603285805) true = box27919_4_gram85_right := by decide +kernel

private def box27919_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram85_left.bind (run row27919Orientation.signs 5 0x42534031327043717031))).map Grid.toRows)
private def box27919_4_gram86_run0 : Option (Grid 12) := box27919_4_gram86_run0Rows.map Grid.ofRows
private theorem box27919_4_gram86_run0_eq : (box27919_4_gram85_left.bind (run row27919Orientation.signs 5 0x42534031327043717031)) = box27919_4_gram86_run0 := by decide +kernel

private theorem box27919_4_gram86_run : box27919_4_gram85_left.bind (run row27919Orientation.signs 5 0x42534031327043717031) = box27919_4_gram86_run0 :=
  box27919_4_gram86_run0_eq

private def box27919_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram86_run0 0 0 1 7 (-70704036950017) false).map Grid.toRows)
private def box27919_4_gram86_left : Option (Grid 12) := box27919_4_gram86_leftRows.map Grid.ofRows
private theorem box27919_4_gram86_left_eq : splitChild? row27919Orientation.signs box27919_4_gram86_run0 0 0 1 7 (-70704036950017) false = box27919_4_gram86_left := by decide +kernel

private def box27919_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram86_run0 0 0 1 7 (-70704036950017) true).map Grid.toRows)
private def box27919_4_gram86_right : Option (Grid 12) := box27919_4_gram86_rightRows.map Grid.ofRows
private theorem box27919_4_gram86_right_eq : splitChild? row27919Orientation.signs box27919_4_gram86_run0 0 0 1 7 (-70704036950017) true = box27919_4_gram86_right := by decide +kernel

private def box27919_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram86_left.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_4_gram87_run0 : Option (Grid 12) := box27919_4_gram87_run0Rows.map Grid.ofRows
private theorem box27919_4_gram87_run0_eq : (box27919_4_gram86_left.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_4_gram87_run0 := by decide +kernel

private theorem box27919_4_gram87_run : box27919_4_gram86_left.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031) = box27919_4_gram87_run0 :=
  box27919_4_gram87_run0_eq

def box27919_4_gram87 : Tree 12 := .close 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_4_gram87_checked : box27919_4_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram86_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram87_run (by decide +kernel)

private def box27919_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram86_right.bind (run row27919Orientation.signs 27 0x21a552a4a574a274a174a754a793a593a3524271a574a27452732173a7915341423142703270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_4_gram88_run0 : Option (Grid 12) := box27919_4_gram88_run0Rows.map Grid.ofRows
private theorem box27919_4_gram88_run0_eq : (box27919_4_gram86_right.bind (run row27919Orientation.signs 27 0x21a552a4a574a274a174a754a793a593a3524271a574a27452732173a7915341423142703270a1949173975394535471537143717031)) = box27919_4_gram88_run0 := by decide +kernel

private theorem box27919_4_gram88_run : box27919_4_gram86_right.bind (run row27919Orientation.signs 27 0x21a552a4a574a274a174a754a793a593a3524271a574a27452732173a7915341423142703270a1949173975394535471537143717031) = box27919_4_gram88_run0 :=
  box27919_4_gram88_run0_eq

def box27919_4_gram88 : Tree 12 := .close 27 0x21a552a4a574a274a174a754a793a593a3524271a574a27452732173a7915341423142703270a1949173975394535471537143717031
private theorem box27919_4_gram88_checked : box27919_4_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram86_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram88_run (by decide +kernel)

def box27919_4_gram86 : Tree 12 := .split 5 0x42534031327043717031 1 7 (-70704036950017) box27919_4_gram87 box27919_4_gram88
private theorem box27919_4_gram86_checked : box27919_4_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram85_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram86_run box27919_4_gram86_left_eq box27919_4_gram86_right_eq box27919_4_gram87_checked box27919_4_gram88_checked

private def box27919_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram85_right.bind (run row27919Orientation.signs 8 0x97839873827397534253987143713270))).map Grid.toRows)
private def box27919_4_gram89_run0 : Option (Grid 12) := box27919_4_gram89_run0Rows.map Grid.ofRows
private theorem box27919_4_gram89_run0_eq : (box27919_4_gram85_right.bind (run row27919Orientation.signs 8 0x97839873827397534253987143713270)) = box27919_4_gram89_run0 := by decide +kernel

private theorem box27919_4_gram89_run : box27919_4_gram85_right.bind (run row27919Orientation.signs 8 0x97839873827397534253987143713270) = box27919_4_gram89_run0 :=
  box27919_4_gram89_run0_eq

private def box27919_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram89_run0 0 0 1 7 (-70704036950017) false).map Grid.toRows)
private def box27919_4_gram89_left : Option (Grid 12) := box27919_4_gram89_leftRows.map Grid.ofRows
private theorem box27919_4_gram89_left_eq : splitChild? row27919Orientation.signs box27919_4_gram89_run0 0 0 1 7 (-70704036950017) false = box27919_4_gram89_left := by decide +kernel

private def box27919_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram89_run0 0 0 1 7 (-70704036950017) true).map Grid.toRows)
private def box27919_4_gram89_right : Option (Grid 12) := box27919_4_gram89_rightRows.map Grid.ofRows
private theorem box27919_4_gram89_right_eq : splitChild? row27919Orientation.signs box27919_4_gram89_run0 0 0 1 7 (-70704036950017) true = box27919_4_gram89_right := by decide +kernel

private def box27919_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram89_left.bind (run row27919Orientation.signs 28 0x732032a5a395a295a574a274a593a352a79142712180a574a1749253a79153413270a1945273917380739753945354715371437132717031))).map Grid.toRows)
private def box27919_4_gram90_run0 : Option (Grid 12) := box27919_4_gram90_run0Rows.map Grid.ofRows
private theorem box27919_4_gram90_run0_eq : (box27919_4_gram89_left.bind (run row27919Orientation.signs 28 0x732032a5a395a295a574a274a593a352a79142712180a574a1749253a79153413270a1945273917380739753945354715371437132717031)) = box27919_4_gram90_run0 := by decide +kernel

private theorem box27919_4_gram90_run : box27919_4_gram89_left.bind (run row27919Orientation.signs 28 0x732032a5a395a295a574a274a593a352a79142712180a574a1749253a79153413270a1945273917380739753945354715371437132717031) = box27919_4_gram90_run0 :=
  box27919_4_gram90_run0_eq

def box27919_4_gram90 : Tree 12 := .close 28 0x732032a5a395a295a574a274a593a352a79142712180a574a1749253a79153413270a1945273917380739753945354715371437132717031
private theorem box27919_4_gram90_checked : box27919_4_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram89_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram90_run (by decide +kernel)

private def box27919_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram89_right.bind (run row27919Orientation.signs 27 0x732032a5a395a295a574a274a793a5939253a352a574a274a7914271534121803270a194527391738073975394535471537143717031))).map Grid.toRows)
private def box27919_4_gram91_run0 : Option (Grid 12) := box27919_4_gram91_run0Rows.map Grid.ofRows
private theorem box27919_4_gram91_run0_eq : (box27919_4_gram89_right.bind (run row27919Orientation.signs 27 0x732032a5a395a295a574a274a793a5939253a352a574a274a7914271534121803270a194527391738073975394535471537143717031)) = box27919_4_gram91_run0 := by decide +kernel

private theorem box27919_4_gram91_run : box27919_4_gram89_right.bind (run row27919Orientation.signs 27 0x732032a5a395a295a574a274a793a5939253a352a574a274a7914271534121803270a194527391738073975394535471537143717031) = box27919_4_gram91_run0 :=
  box27919_4_gram91_run0_eq

def box27919_4_gram91 : Tree 12 := .close 27 0x732032a5a395a295a574a274a793a5939253a352a574a274a7914271534121803270a194527391738073975394535471537143717031
private theorem box27919_4_gram91_checked : box27919_4_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram89_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram91_run (by decide +kernel)

def box27919_4_gram89 : Tree 12 := .split 8 0x97839873827397534253987143713270 1 7 (-70704036950017) box27919_4_gram90 box27919_4_gram91
private theorem box27919_4_gram89_checked : box27919_4_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram85_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram89_run box27919_4_gram89_left_eq box27919_4_gram89_right_eq box27919_4_gram90_checked box27919_4_gram91_checked

def box27919_4_gram85 : Tree 12 := .split 7 0x9173975353419783817343717031 3 7 (76570603285805) box27919_4_gram86 box27919_4_gram89
private theorem box27919_4_gram85_checked : box27919_4_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram77_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram85_run box27919_4_gram85_left_eq box27919_4_gram85_right_eq box27919_4_gram86_checked box27919_4_gram89_checked

def box27919_4_gram77 : Tree 12 := .split 2 0x43755371 1 7 (-76570603285807) box27919_4_gram78 box27919_4_gram85
private theorem box27919_4_gram77_checked : box27919_4_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram76_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram77_run box27919_4_gram77_left_eq box27919_4_gram77_right_eq box27919_4_gram78_checked box27919_4_gram85_checked

private def box27919_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram76_right.bind (run row27919Orientation.signs 9 0x321097832130321098759783217397533271))).map Grid.toRows)
private def box27919_4_gram92_run0 : Option (Grid 12) := box27919_4_gram92_run0Rows.map Grid.ofRows
private theorem box27919_4_gram92_run0_eq : (box27919_4_gram76_right.bind (run row27919Orientation.signs 9 0x321097832130321098759783217397533271)) = box27919_4_gram92_run0 := by decide +kernel

private theorem box27919_4_gram92_run : box27919_4_gram76_right.bind (run row27919Orientation.signs 9 0x321097832130321098759783217397533271) = box27919_4_gram92_run0 :=
  box27919_4_gram92_run0_eq

private def box27919_4_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram92_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27919_4_gram92_left : Option (Grid 12) := box27919_4_gram92_leftRows.map Grid.ofRows
private theorem box27919_4_gram92_left_eq : splitChild? row27919Orientation.signs box27919_4_gram92_run0 0 0 1 7 (-76570603285807) false = box27919_4_gram92_left := by decide +kernel

private def box27919_4_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram92_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27919_4_gram92_right : Option (Grid 12) := box27919_4_gram92_rightRows.map Grid.ofRows
private theorem box27919_4_gram92_right_eq : splitChild? row27919Orientation.signs box27919_4_gram92_run0 0 0 1 7 (-76570603285807) true = box27919_4_gram92_right := by decide +kernel

private def box27919_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram92_left.bind (run row27919Orientation.signs 5 0x32102130321021303271))).map Grid.toRows)
private def box27919_4_gram93_run0 : Option (Grid 12) := box27919_4_gram93_run0Rows.map Grid.ofRows
private theorem box27919_4_gram93_run0_eq : (box27919_4_gram92_left.bind (run row27919Orientation.signs 5 0x32102130321021303271)) = box27919_4_gram93_run0 := by decide +kernel

private theorem box27919_4_gram93_run : box27919_4_gram92_left.bind (run row27919Orientation.signs 5 0x32102130321021303271) = box27919_4_gram93_run0 :=
  box27919_4_gram93_run0_eq

private def box27919_4_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram93_run0 0 0 3 7 (100036868628963) false).map Grid.toRows)
private def box27919_4_gram93_left : Option (Grid 12) := box27919_4_gram93_leftRows.map Grid.ofRows
private theorem box27919_4_gram93_left_eq : splitChild? row27919Orientation.signs box27919_4_gram93_run0 0 0 3 7 (100036868628963) false = box27919_4_gram93_left := by decide +kernel

private def box27919_4_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram93_run0 0 0 3 7 (100036868628963) true).map Grid.toRows)
private def box27919_4_gram93_right : Option (Grid 12) := box27919_4_gram93_rightRows.map Grid.ofRows
private theorem box27919_4_gram93_right_eq : splitChild? row27919Orientation.signs box27919_4_gram93_run0 0 0 3 7 (100036868628963) true = box27919_4_gram93_right := by decide +kernel

private def box27919_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram93_left.bind (run row27919Orientation.signs 6 0xb753b397b753978398738173))).map Grid.toRows)
private def box27919_4_gram94_run0 : Option (Grid 12) := box27919_4_gram94_run0Rows.map Grid.ofRows
private theorem box27919_4_gram94_run0_eq : (box27919_4_gram93_left.bind (run row27919Orientation.signs 6 0xb753b397b753978398738173)) = box27919_4_gram94_run0 := by decide +kernel

private theorem box27919_4_gram94_run : box27919_4_gram93_left.bind (run row27919Orientation.signs 6 0xb753b397b753978398738173) = box27919_4_gram94_run0 :=
  box27919_4_gram94_run0_eq

private def box27919_4_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram94_run0 0 0 1 7 (-82437169621597) false).map Grid.toRows)
private def box27919_4_gram94_left : Option (Grid 12) := box27919_4_gram94_leftRows.map Grid.ofRows
private theorem box27919_4_gram94_left_eq : splitChild? row27919Orientation.signs box27919_4_gram94_run0 0 0 1 7 (-82437169621597) false = box27919_4_gram94_left := by decide +kernel

private def box27919_4_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram94_run0 0 0 1 7 (-82437169621597) true).map Grid.toRows)
private def box27919_4_gram94_right : Option (Grid 12) := box27919_4_gram94_rightRows.map Grid.ofRows
private theorem box27919_4_gram94_right_eq : splitChild? row27919Orientation.signs box27919_4_gram94_run0 0 0 1 7 (-82437169621597) true = box27919_4_gram94_right := by decide +kernel

private def box27919_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram94_left.bind (run row27919Orientation.signs 26 0x21b6b17561736182b781b281827121306320321061b5b1756084b75365828471827152712130b397b78581738073857132717031))).map Grid.toRows)
private def box27919_4_gram95_run0 : Option (Grid 12) := box27919_4_gram95_run0Rows.map Grid.ofRows
private theorem box27919_4_gram95_run0_eq : (box27919_4_gram94_left.bind (run row27919Orientation.signs 26 0x21b6b17561736182b781b281827121306320321061b5b1756084b75365828471827152712130b397b78581738073857132717031)) = box27919_4_gram95_run0 := by decide +kernel

private theorem box27919_4_gram95_run : box27919_4_gram94_left.bind (run row27919Orientation.signs 26 0x21b6b17561736182b781b281827121306320321061b5b1756084b75365828471827152712130b397b78581738073857132717031) = box27919_4_gram95_run0 :=
  box27919_4_gram95_run0_eq

def box27919_4_gram95 : Tree 12 := .close 26 0x21b6b17561736182b781b281827121306320321061b5b1756084b75365828471827152712130b397b78581738073857132717031
private theorem box27919_4_gram95_checked : box27919_4_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram94_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram95_run (by decide +kernel)

private def box27919_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram94_right.bind (run row27919Orientation.signs 28 0x321021b6b1756184b7536182b28182712180b39761b5b785b175b75365828571847182712180b397b7858573817380738571537182717031))).map Grid.toRows)
private def box27919_4_gram96_run0 : Option (Grid 12) := box27919_4_gram96_run0Rows.map Grid.ofRows
private theorem box27919_4_gram96_run0_eq : (box27919_4_gram94_right.bind (run row27919Orientation.signs 28 0x321021b6b1756184b7536182b28182712180b39761b5b785b175b75365828571847182712180b397b7858573817380738571537182717031)) = box27919_4_gram96_run0 := by decide +kernel

private theorem box27919_4_gram96_run : box27919_4_gram94_right.bind (run row27919Orientation.signs 28 0x321021b6b1756184b7536182b28182712180b39761b5b785b175b75365828571847182712180b397b7858573817380738571537182717031) = box27919_4_gram96_run0 :=
  box27919_4_gram96_run0_eq

def box27919_4_gram96 : Tree 12 := .close 28 0x321021b6b1756184b7536182b28182712180b39761b5b785b175b75365828571847182712180b397b7858573817380738571537182717031
private theorem box27919_4_gram96_checked : box27919_4_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram94_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram96_run (by decide +kernel)

def box27919_4_gram94 : Tree 12 := .split 6 0xb753b397b753978398738173 1 7 (-82437169621597) box27919_4_gram95 box27919_4_gram96
private theorem box27919_4_gram94_checked : box27919_4_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram93_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram94_run box27919_4_gram94_left_eq box27919_4_gram94_right_eq box27919_4_gram95_checked box27919_4_gram96_checked

private def box27919_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram93_right.bind (run row27919Orientation.signs 20 0x21b6617361826152b28121306320b1756084b7536582b39797839873827381738073b75332717031))).map Grid.toRows)
private def box27919_4_gram97_run0 : Option (Grid 12) := box27919_4_gram97_run0Rows.map Grid.ofRows
private theorem box27919_4_gram97_run0_eq : (box27919_4_gram93_right.bind (run row27919Orientation.signs 20 0x21b6617361826152b28121306320b1756084b7536582b39797839873827381738073b75332717031)) = box27919_4_gram97_run0 := by decide +kernel

private theorem box27919_4_gram97_run : box27919_4_gram93_right.bind (run row27919Orientation.signs 20 0x21b6617361826152b28121306320b1756084b7536582b39797839873827381738073b75332717031) = box27919_4_gram97_run0 :=
  box27919_4_gram97_run0_eq

def box27919_4_gram97 : Tree 12 := .close 20 0x21b6617361826152b28121306320b1756084b7536582b39797839873827381738073b75332717031
private theorem box27919_4_gram97_checked : box27919_4_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram93_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram97_run (by decide +kernel)

def box27919_4_gram93 : Tree 12 := .split 5 0x32102130321021303271 3 7 (100036868628963) box27919_4_gram94 box27919_4_gram97
private theorem box27919_4_gram93_checked : box27919_4_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram92_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram93_run box27919_4_gram93_left_eq box27919_4_gram93_right_eq box27919_4_gram94_checked box27919_4_gram97_checked

private def box27919_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram92_right.bind (run row27919Orientation.signs 3 0x437554715371))).map Grid.toRows)
private def box27919_4_gram98_run0 : Option (Grid 12) := box27919_4_gram98_run0Rows.map Grid.ofRows
private theorem box27919_4_gram98_run0_eq : (box27919_4_gram92_right.bind (run row27919Orientation.signs 3 0x437554715371)) = box27919_4_gram98_run0 := by decide +kernel

private theorem box27919_4_gram98_run : box27919_4_gram92_right.bind (run row27919Orientation.signs 3 0x437554715371) = box27919_4_gram98_run0 :=
  box27919_4_gram98_run0_eq

private def box27919_4_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram98_run0 0 0 3 7 (100036868628963) false).map Grid.toRows)
private def box27919_4_gram98_left : Option (Grid 12) := box27919_4_gram98_leftRows.map Grid.ofRows
private theorem box27919_4_gram98_left_eq : splitChild? row27919Orientation.signs box27919_4_gram98_run0 0 0 3 7 (100036868628963) false = box27919_4_gram98_left := by decide +kernel

private def box27919_4_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram98_run0 0 0 3 7 (100036868628963) true).map Grid.toRows)
private def box27919_4_gram98_right : Option (Grid 12) := box27919_4_gram98_rightRows.map Grid.ofRows
private theorem box27919_4_gram98_right_eq : splitChild? row27919Orientation.signs box27919_4_gram98_run0 0 0 3 7 (100036868628963) true = box27919_4_gram98_right := by decide +kernel

private def box27919_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram98_left.bind (run row27919Orientation.signs 19 0x2180b75382712180b397b753827121804031b785978398738573827381738073537143717031))).map Grid.toRows)
private def box27919_4_gram99_run0 : Option (Grid 12) := box27919_4_gram99_run0Rows.map Grid.ofRows
private theorem box27919_4_gram99_run0_eq : (box27919_4_gram98_left.bind (run row27919Orientation.signs 19 0x2180b75382712180b397b753827121804031b785978398738573827381738073537143717031)) = box27919_4_gram99_run0 := by decide +kernel

private theorem box27919_4_gram99_run : box27919_4_gram98_left.bind (run row27919Orientation.signs 19 0x2180b75382712180b397b753827121804031b785978398738573827381738073537143717031) = box27919_4_gram99_run0 :=
  box27919_4_gram99_run0_eq

private def box27919_4_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram99_run0 0 0 1 7 (-70704036950017) false).map Grid.toRows)
private def box27919_4_gram99_left : Option (Grid 12) := box27919_4_gram99_leftRows.map Grid.ofRows
private theorem box27919_4_gram99_left_eq : splitChild? row27919Orientation.signs box27919_4_gram99_run0 0 0 1 7 (-70704036950017) false = box27919_4_gram99_left := by decide +kernel

private def box27919_4_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram99_run0 0 0 1 7 (-70704036950017) true).map Grid.toRows)
private def box27919_4_gram99_right : Option (Grid 12) := box27919_4_gram99_rightRows.map Grid.ofRows
private theorem box27919_4_gram99_right_eq : splitChild? row27919Orientation.signs box27919_4_gram99_run0 0 0 1 7 (-70704036950017) true = box27919_4_gram99_right := by decide +kernel

private def box27919_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram99_left.bind (run row27919Orientation.signs 25 0x321021b6b285b1756184b753618285718271527164802180b39761b5b785b175817380736582857184718271527132717031))).map Grid.toRows)
private def box27919_4_gram100_run0 : Option (Grid 12) := box27919_4_gram100_run0Rows.map Grid.ofRows
private theorem box27919_4_gram100_run0_eq : (box27919_4_gram99_left.bind (run row27919Orientation.signs 25 0x321021b6b285b1756184b753618285718271527164802180b39761b5b785b175817380736582857184718271527132717031)) = box27919_4_gram100_run0 := by decide +kernel

private theorem box27919_4_gram100_run : box27919_4_gram99_left.bind (run row27919Orientation.signs 25 0x321021b6b285b1756184b753618285718271527164802180b39761b5b785b175817380736582857184718271527132717031) = box27919_4_gram100_run0 :=
  box27919_4_gram100_run0_eq

def box27919_4_gram100 : Tree 12 := .close 25 0x321021b6b285b1756184b753618285718271527164802180b39761b5b785b175817380736582857184718271527132717031
private theorem box27919_4_gram100_checked : box27919_4_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram99_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram100_run (by decide +kernel)

private def box27919_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram99_right.bind (run row27919Orientation.signs 21 0x21b6b285b1756184b753618285718471827152712180b39761b5b785b175817380736582857182717031))).map Grid.toRows)
private def box27919_4_gram101_run0 : Option (Grid 12) := box27919_4_gram101_run0Rows.map Grid.ofRows
private theorem box27919_4_gram101_run0_eq : (box27919_4_gram99_right.bind (run row27919Orientation.signs 21 0x21b6b285b1756184b753618285718471827152712180b39761b5b785b175817380736582857182717031)) = box27919_4_gram101_run0 := by decide +kernel

private theorem box27919_4_gram101_run : box27919_4_gram99_right.bind (run row27919Orientation.signs 21 0x21b6b285b1756184b753618285718471827152712180b39761b5b785b175817380736582857182717031) = box27919_4_gram101_run0 :=
  box27919_4_gram101_run0_eq

def box27919_4_gram101 : Tree 12 := .close 21 0x21b6b285b1756184b753618285718471827152712180b39761b5b785b175817380736582857182717031
private theorem box27919_4_gram101_checked : box27919_4_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram99_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram101_run (by decide +kernel)

def box27919_4_gram99 : Tree 12 := .split 19 0x2180b75382712180b397b753827121804031b785978398738573827381738073537143717031 1 7 (-70704036950017) box27919_4_gram100 box27919_4_gram101
private theorem box27919_4_gram99_checked : box27919_4_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram98_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram99_run box27919_4_gram99_left_eq box27919_4_gram99_right_eq box27919_4_gram100_checked box27919_4_gram101_checked

private def box27919_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram98_right.bind (run row27919Orientation.signs 32 0x2086867382736382608263728062763260816371321082736182615252712180632032108273658221803210827321803210608485718471827140312180827381738073437132717031))).map Grid.toRows)
private def box27919_4_gram102_run0 : Option (Grid 12) := box27919_4_gram102_run0Rows.map Grid.ofRows
private theorem box27919_4_gram102_run0_eq : (box27919_4_gram98_right.bind (run row27919Orientation.signs 32 0x2086867382736382608263728062763260816371321082736182615252712180632032108273658221803210827321803210608485718471827140312180827381738073437132717031)) = box27919_4_gram102_run0 := by decide +kernel

private def box27919_4_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram102_run0.bind (run row27919Orientation.signs 5 0x20868673827363826082))).map Grid.toRows)
private def box27919_4_gram102_run32 : Option (Grid 12) := box27919_4_gram102_run32Rows.map Grid.ofRows
private theorem box27919_4_gram102_run32_eq : (box27919_4_gram102_run0.bind (run row27919Orientation.signs 5 0x20868673827363826082)) = box27919_4_gram102_run32 := by decide +kernel

private theorem box27919_4_gram102_run : box27919_4_gram98_right.bind (run row27919Orientation.signs 37 0x2086867382736382608263728062763260816371321082736182615252712180632032108273658221803210827321803210608485718471827140312180827381738073437132717031) = box27919_4_gram102_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0x2086867382736382608263728062763260816371321082736182615252712180632032108273658221803210827321803210608485718471827140312180827381738073437132717031 box27919_4_gram102_run0_eq (box27919_4_gram102_run32_eq)

def box27919_4_gram102 : Tree 12 := .close 37 0x2086867382736382608263728062763260816371321082736182615252712180632032108273658221803210827321803210608485718471827140312180827381738073437132717031
private theorem box27919_4_gram102_checked : box27919_4_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram98_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram102_run (by decide +kernel)

def box27919_4_gram98 : Tree 12 := .split 3 0x437554715371 3 7 (100036868628963) box27919_4_gram99 box27919_4_gram102
private theorem box27919_4_gram98_checked : box27919_4_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram92_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram98_run box27919_4_gram98_left_eq box27919_4_gram98_right_eq box27919_4_gram99_checked box27919_4_gram102_checked

def box27919_4_gram92 : Tree 12 := .split 9 0x321097832130321098759783217397533271 1 7 (-76570603285807) box27919_4_gram93 box27919_4_gram98
private theorem box27919_4_gram92_checked : box27919_4_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram76_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram92_run box27919_4_gram92_left_eq box27919_4_gram92_right_eq box27919_4_gram93_checked box27919_4_gram98_checked

def box27919_4_gram76 : Tree 12 := .split 3 0x985385415471 3 7 (88303735957384) box27919_4_gram77 box27919_4_gram92
private theorem box27919_4_gram76_checked : box27919_4_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram62_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram76_run box27919_4_gram76_left_eq box27919_4_gram76_right_eq box27919_4_gram77_checked box27919_4_gram92_checked

def box27919_4_gram62 : Tree 12 := .split 0 0x0 1 7 (-88303735957386) box27919_4_gram63 box27919_4_gram76
theorem box27919_4_gram62_checked : box27919_4_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram62_run box27919_4_gram62_left_eq box27919_4_gram62_right_eq box27919_4_gram63_checked box27919_4_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
