module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram29_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_6_gram61_run0 : Option (Grid 12) := box27679_6_gram61_run0Rows.map Grid.ofRows
private theorem box27679_6_gram61_run0_eq : (box27679_6_gram29_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_6_gram61_run0 := by decide +kernel

private theorem box27679_6_gram61_run : box27679_6_gram29_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_6_gram61_run0 :=
  box27679_6_gram61_run0_eq

private def box27679_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram61_run0 0 0 1 7 (-134999481280930) false).map Grid.toRows)
private def box27679_6_gram61_left : Option (Grid 12) := box27679_6_gram61_leftRows.map Grid.ofRows
private theorem box27679_6_gram61_left_eq : splitChild? row27679Orientation.signs box27679_6_gram61_run0 0 0 1 7 (-134999481280930) false = box27679_6_gram61_left := by decide +kernel

private def box27679_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram61_run0 0 0 1 7 (-134999481280930) true).map Grid.toRows)
private def box27679_6_gram61_right : Option (Grid 12) := box27679_6_gram61_rightRows.map Grid.ofRows
private theorem box27679_6_gram61_right_eq : splitChild? row27679Orientation.signs box27679_6_gram61_run0 0 0 1 7 (-134999481280930) true = box27679_6_gram61_right := by decide +kernel

private def box27679_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram61_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_6_gram62_run0 : Option (Grid 12) := box27679_6_gram62_run0Rows.map Grid.ofRows
private theorem box27679_6_gram62_run0_eq : (box27679_6_gram61_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_6_gram62_run0 := by decide +kernel

private theorem box27679_6_gram62_run : box27679_6_gram61_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_6_gram62_run0 :=
  box27679_6_gram62_run0_eq

def box27679_6_gram62 : Tree 12 := .close 1 0x4173
private theorem box27679_6_gram62_checked : box27679_6_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram62_run (by decide +kernel)

private def box27679_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram61_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_6_gram63_run0 : Option (Grid 12) := box27679_6_gram63_run0Rows.map Grid.ofRows
private theorem box27679_6_gram63_run0_eq : (box27679_6_gram61_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_6_gram63_run0 := by decide +kernel

private theorem box27679_6_gram63_run : box27679_6_gram61_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_6_gram63_run0 :=
  box27679_6_gram63_run0_eq

private def box27679_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram63_run0 0 0 3 4 (186234353469029) false).map Grid.toRows)
private def box27679_6_gram63_left : Option (Grid 12) := box27679_6_gram63_leftRows.map Grid.ofRows
private theorem box27679_6_gram63_left_eq : splitChild? row27679Orientation.signs box27679_6_gram63_run0 0 0 3 4 (186234353469029) false = box27679_6_gram63_left := by decide +kernel

private def box27679_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram63_run0 0 0 3 4 (186234353469029) true).map Grid.toRows)
private def box27679_6_gram63_right : Option (Grid 12) := box27679_6_gram63_rightRows.map Grid.ofRows
private theorem box27679_6_gram63_right_eq : splitChild? row27679Orientation.signs box27679_6_gram63_run0 0 0 3 4 (186234353469029) true = box27679_6_gram63_right := by decide +kernel

private def box27679_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram63_left.bind (run row27679Orientation.signs 7 0x8193b08398439143804370434031))).map Grid.toRows)
private def box27679_6_gram64_run0 : Option (Grid 12) := box27679_6_gram64_run0Rows.map Grid.ofRows
private theorem box27679_6_gram64_run0_eq : (box27679_6_gram63_left.bind (run row27679Orientation.signs 7 0x8193b08398439143804370434031)) = box27679_6_gram64_run0 := by decide +kernel

private theorem box27679_6_gram64_run : box27679_6_gram63_left.bind (run row27679Orientation.signs 7 0x8193b08398439143804370434031) = box27679_6_gram64_run0 :=
  box27679_6_gram64_run0_eq

private def box27679_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram64_run0 0 0 1 7 (-117665792829966) false).map Grid.toRows)
private def box27679_6_gram64_left : Option (Grid 12) := box27679_6_gram64_leftRows.map Grid.ofRows
private theorem box27679_6_gram64_left_eq : splitChild? row27679Orientation.signs box27679_6_gram64_run0 0 0 1 7 (-117665792829966) false = box27679_6_gram64_left := by decide +kernel

private def box27679_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram64_run0 0 0 1 7 (-117665792829966) true).map Grid.toRows)
private def box27679_6_gram64_right : Option (Grid 12) := box27679_6_gram64_rightRows.map Grid.ofRows
private theorem box27679_6_gram64_right_eq : splitChild? row27679Orientation.signs box27679_6_gram64_run0 0 0 1 7 (-117665792829966) true = box27679_6_gram64_right := by decide +kernel

private def box27679_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram64_left.bind (run row27679Orientation.signs 32 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4b584b793b083a8735471b49075bab5a785a7b3a7b7a5a375b584b084a854a35485715471537175bab5a7a397b7a5a475b5848571547175bab5848571547175bab584b79385735471b490974075bab584b084b79390735471b490974075bab584b084b793907385417031b4909740a387b0848473907354717341973175317031))).map Grid.toRows)
private def box27679_6_gram65_run0 : Option (Grid 12) := box27679_6_gram65_run0Rows.map Grid.ofRows
private theorem box27679_6_gram65_run0_eq : (box27679_6_gram64_left.bind (run row27679Orientation.signs 32 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4b584b793b083a8735471b49075bab5a785a7b3a7b7a5a375b584b084a854a35485715471537175bab5a7a397b7a5a475b5848571547175bab5848571547175bab584b79385735471b490974075bab584b084b79390735471b490974075bab584b084b793907385417031b4909740a387b0848473907354717341973175317031)) = box27679_6_gram65_run0 := by decide +kernel

private def box27679_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram65_run0.bind (run row27679Orientation.signs 32 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4b584b793b083a8735471b49075bab5a785a7b3a7b7a5a375b584b084a854a35485715471537175bab5a7a397b7a5a475b5848571547175bab5848571547175ba))).map Grid.toRows)
private def box27679_6_gram65_run32 : Option (Grid 12) := box27679_6_gram65_run32Rows.map Grid.ofRows
private theorem box27679_6_gram65_run32_eq : (box27679_6_gram65_run0.bind (run row27679Orientation.signs 32 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4b584b793b083a8735471b49075bab5a785a7b3a7b7a5a375b584b084a854a35485715471537175bab5a7a397b7a5a475b5848571547175bab5848571547175ba)) = box27679_6_gram65_run32 := by decide +kernel

private def box27679_6_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram65_run32.bind (run row27679Orientation.signs 23 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4))).map Grid.toRows)
private def box27679_6_gram65_run64 : Option (Grid 12) := box27679_6_gram65_run64Rows.map Grid.ofRows
private theorem box27679_6_gram65_run64_eq : (box27679_6_gram65_run32.bind (run row27679Orientation.signs 23 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4)) = box27679_6_gram65_run64 := by decide +kernel

private theorem box27679_6_gram65_run : box27679_6_gram64_left.bind (run row27679Orientation.signs 87 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4b584b793b083a8735471b49075bab5a785a7b3a7b7a5a375b584b084a854a35485715471537175bab5a7a397b7a5a475b5848571547175bab5848571547175bab584b79385735471b490974075bab584b084b79390735471b490974075bab584b084b793907385417031b4909740a387b0848473907354717341973175317031) = box27679_6_gram65_run64 :=
  run_from_eq row27679Orientation.signs 32 55 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4b584b793b083a8735471b49075bab5a785a7b3a7b7a5a375b584b084a854a35485715471537175bab5a7a397b7a5a475b5848571547175bab5848571547175bab584b79385735471b490974075bab584b084b79390735471b490974075bab584b084b793907385417031b4909740a387b0848473907354717341973175317031 box27679_6_gram65_run0_eq (run_from_eq row27679Orientation.signs 32 23 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4b584b793b083a8735471b49075bab5a785a7b3a7b7a5a375b584b084a854a35485715471537175bab5a7a397b7a5a475b5848571547175bab5848571547175ba box27679_6_gram65_run32_eq (box27679_6_gram65_run64_eq))

def box27679_6_gram65 : Tree 12 := .close 87 0xa385a875a375a8b485b4b5a454715371b49075baa475b584b084b754b05450735471b49075baa4b8b5a7b7a585b4b584b793b083a8735471b49075bab5a785a7b3a7b7a5a375b584b084a854a35485715471537175bab5a7a397b7a5a475b5848571547175bab5848571547175bab584b79385735471b490974075bab584b084b79390735471b490974075bab584b084b793907385417031b4909740a387b0848473907354717341973175317031
private theorem box27679_6_gram65_checked : box27679_6_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram65_run (by decide +kernel)

private def box27679_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram64_right.bind (run row27679Orientation.signs 2 0x54717341))).map Grid.toRows)
private def box27679_6_gram66_run0 : Option (Grid 12) := box27679_6_gram66_run0Rows.map Grid.ofRows
private theorem box27679_6_gram66_run0_eq : (box27679_6_gram64_right.bind (run row27679Orientation.signs 2 0x54717341)) = box27679_6_gram66_run0 := by decide +kernel

private theorem box27679_6_gram66_run : box27679_6_gram64_right.bind (run row27679Orientation.signs 2 0x54717341) = box27679_6_gram66_run0 :=
  box27679_6_gram66_run0_eq

private def box27679_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram66_run0 0 0 3 4 (176164562960022) false).map Grid.toRows)
private def box27679_6_gram66_left : Option (Grid 12) := box27679_6_gram66_leftRows.map Grid.ofRows
private theorem box27679_6_gram66_left_eq : splitChild? row27679Orientation.signs box27679_6_gram66_run0 0 0 3 4 (176164562960022) false = box27679_6_gram66_left := by decide +kernel

private def box27679_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram66_run0 0 0 3 4 (176164562960022) true).map Grid.toRows)
private def box27679_6_gram66_right : Option (Grid 12) := box27679_6_gram66_rightRows.map Grid.ofRows
private theorem box27679_6_gram66_right_eq : splitChild? row27679Orientation.signs box27679_6_gram66_run0 0 0 3 4 (176164562960022) true = box27679_6_gram66_right := by decide +kernel

private def box27679_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram66_left.bind (run row27679Orientation.signs 16 0xb084b490b08485419831b4909140b19381938473984391439043804350414031))).map Grid.toRows)
private def box27679_6_gram67_run0 : Option (Grid 12) := box27679_6_gram67_run0Rows.map Grid.ofRows
private theorem box27679_6_gram67_run0_eq : (box27679_6_gram66_left.bind (run row27679Orientation.signs 16 0xb084b490b08485419831b4909140b19381938473984391439043804350414031)) = box27679_6_gram67_run0 := by decide +kernel

private theorem box27679_6_gram67_run : box27679_6_gram66_left.bind (run row27679Orientation.signs 16 0xb084b490b08485419831b4909140b19381938473984391439043804350414031) = box27679_6_gram67_run0 :=
  box27679_6_gram67_run0_eq

private def box27679_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram67_run0 0 0 1 7 (-108998948604484) false).map Grid.toRows)
private def box27679_6_gram67_left : Option (Grid 12) := box27679_6_gram67_leftRows.map Grid.ofRows
private theorem box27679_6_gram67_left_eq : splitChild? row27679Orientation.signs box27679_6_gram67_run0 0 0 1 7 (-108998948604484) false = box27679_6_gram67_left := by decide +kernel

private def box27679_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram67_run0 0 0 1 7 (-108998948604484) true).map Grid.toRows)
private def box27679_6_gram67_right : Option (Grid 12) := box27679_6_gram67_rightRows.map Grid.ofRows
private theorem box27679_6_gram67_right_eq : splitChild? row27679Orientation.signs box27679_6_gram67_run0 0 0 1 7 (-108998948604484) true = box27679_6_gram67_right := by decide +kernel

private def box27679_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram67_left.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a1759765b5847632753295718571547175bab5a7639775965296b584927352737632957185715471b7903270b740974075ba6397b58475637632547185417031b790b4903270974075bab584b084b793847354719741734170417031b490))).map Grid.toRows)
private def box27679_6_gram68_run0 : Option (Grid 12) := box27679_6_gram68_run0Rows.map Grid.ofRows
private theorem box27679_6_gram68_run0_eq : (box27679_6_gram67_left.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a1759765b5847632753295718571547175bab5a7639775965296b584927352737632957185715471b7903270b740974075ba6397b58475637632547185417031b790b4903270974075bab584b084b793847354719741734170417031b490)) = box27679_6_gram68_run0 := by decide +kernel

private def box27679_6_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram68_run0.bind (run row27679Orientation.signs 18 0xb1a7b197b7a5a1759765b5847632753295718571547175bab5a7639775965296b5849273))).map Grid.toRows)
private def box27679_6_gram68_run32 : Option (Grid 12) := box27679_6_gram68_run32Rows.map Grid.ofRows
private theorem box27679_6_gram68_run32_eq : (box27679_6_gram68_run0.bind (run row27679Orientation.signs 18 0xb1a7b197b7a5a1759765b5847632753295718571547175bab5a7639775965296b5849273)) = box27679_6_gram68_run32 := by decide +kernel

private theorem box27679_6_gram68_run : box27679_6_gram67_left.bind (run row27679Orientation.signs 50 0xb1a7b197b7a5a1759765b5847632753295718571547175bab5a7639775965296b584927352737632957185715471b7903270b740974075ba6397b58475637632547185417031b790b4903270974075bab584b084b793847354719741734170417031b490) = box27679_6_gram68_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0xb1a7b197b7a5a1759765b5847632753295718571547175bab5a7639775965296b584927352737632957185715471b7903270b740974075ba6397b58475637632547185417031b790b4903270974075bab584b084b793847354719741734170417031b490 box27679_6_gram68_run0_eq (box27679_6_gram68_run32_eq)

def box27679_6_gram68 : Tree 12 := .close 50 0xb1a7b197b7a5a1759765b5847632753295718571547175bab5a7639775965296b584927352737632957185715471b7903270b740974075ba6397b58475637632547185417031b790b4903270974075bab584b084b793847354719741734170417031b490
private theorem box27679_6_gram68_checked : box27679_6_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram67_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram68_run (by decide +kernel)

private def box27679_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram67_right.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a1759765b584b754753295718571547175bab5a785a775965296b7a5b5847632753295718571547175ba63977596529685b4b5847632957185715471b790b49075ba85a7a8976397b08475a3756352637632b571b790b490b19092703270974075bab08475637632b7817031b790b49032709740b540a397a387b184b084847354719741734170417031b490))).map Grid.toRows)
private def box27679_6_gram69_run0 : Option (Grid 12) := box27679_6_gram69_run0Rows.map Grid.ofRows
private theorem box27679_6_gram69_run0_eq : (box27679_6_gram67_right.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a1759765b584b754753295718571547175bab5a785a775965296b7a5b5847632753295718571547175ba63977596529685b4b5847632957185715471b790b49075ba85a7a8976397b08475a3756352637632b571b790b490b19092703270974075bab08475637632b7817031b790b49032709740b540a397a387b184b084847354719741734170417031b490)) = box27679_6_gram69_run0 := by decide +kernel

private def box27679_6_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram69_run0.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a1759765b584b754753295718571547175bab5a785a775965296b7a5b5847632753295718571547175ba63977596529685b4b5847632957185715471b790b49075ba85a7a8976397b08475a3))).map Grid.toRows)
private def box27679_6_gram69_run32 : Option (Grid 12) := box27679_6_gram69_run32Rows.map Grid.ofRows
private theorem box27679_6_gram69_run32_eq : (box27679_6_gram69_run0.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a1759765b584b754753295718571547175bab5a785a775965296b7a5b5847632753295718571547175ba63977596529685b4b5847632957185715471b790b49075ba85a7a8976397b08475a3)) = box27679_6_gram69_run32 := by decide +kernel

private def box27679_6_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram69_run32.bind (run row27679Orientation.signs 9 0xb1a7b197b7a5a1759765b584b75475329571))).map Grid.toRows)
private def box27679_6_gram69_run64 : Option (Grid 12) := box27679_6_gram69_run64Rows.map Grid.ofRows
private theorem box27679_6_gram69_run64_eq : (box27679_6_gram69_run32.bind (run row27679Orientation.signs 9 0xb1a7b197b7a5a1759765b584b75475329571)) = box27679_6_gram69_run64 := by decide +kernel

private theorem box27679_6_gram69_run : box27679_6_gram67_right.bind (run row27679Orientation.signs 73 0xb1a7b197b7a5a1759765b584b754753295718571547175bab5a785a775965296b7a5b5847632753295718571547175ba63977596529685b4b5847632957185715471b790b49075ba85a7a8976397b08475a3756352637632b571b790b490b19092703270974075bab08475637632b7817031b790b49032709740b540a397a387b184b084847354719741734170417031b490) = box27679_6_gram69_run64 :=
  run_from_eq row27679Orientation.signs 32 41 0xb1a7b197b7a5a1759765b584b754753295718571547175bab5a785a775965296b7a5b5847632753295718571547175ba63977596529685b4b5847632957185715471b790b49075ba85a7a8976397b08475a3756352637632b571b790b490b19092703270974075bab08475637632b7817031b790b49032709740b540a397a387b184b084847354719741734170417031b490 box27679_6_gram69_run0_eq (run_from_eq row27679Orientation.signs 32 9 0xb1a7b197b7a5a1759765b584b754753295718571547175bab5a785a775965296b7a5b5847632753295718571547175ba63977596529685b4b5847632957185715471b790b49075ba85a7a8976397b08475a3 box27679_6_gram69_run32_eq (box27679_6_gram69_run64_eq))

def box27679_6_gram69 : Tree 12 := .close 73 0xb1a7b197b7a5a1759765b584b754753295718571547175bab5a785a775965296b7a5b5847632753295718571547175ba63977596529685b4b5847632957185715471b790b49075ba85a7a8976397b08475a3756352637632b571b790b490b19092703270974075bab08475637632b7817031b790b49032709740b540a397a387b184b084847354719741734170417031b490
private theorem box27679_6_gram69_checked : box27679_6_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram69_run (by decide +kernel)

def box27679_6_gram67 : Tree 12 := .split 16 0xb084b490b08485419831b4909140b19381938473984391439043804350414031 1 7 (-108998948604484) box27679_6_gram68 box27679_6_gram69
private theorem box27679_6_gram67_checked : box27679_6_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram67_run box27679_6_gram67_left_eq box27679_6_gram67_right_eq box27679_6_gram68_checked box27679_6_gram69_checked

private def box27679_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram66_right.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_6_gram70_run0 : Option (Grid 12) := box27679_6_gram70_run0Rows.map Grid.ofRows
private theorem box27679_6_gram70_run0_eq : (box27679_6_gram66_right.bind (run row27679Orientation.signs 1 0x4173)) = box27679_6_gram70_run0 := by decide +kernel

private theorem box27679_6_gram70_run : box27679_6_gram66_right.bind (run row27679Orientation.signs 1 0x4173) = box27679_6_gram70_run0 :=
  box27679_6_gram70_run0_eq

def box27679_6_gram70 : Tree 12 := .close 1 0x4173
private theorem box27679_6_gram70_checked : box27679_6_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram70_run (by decide +kernel)

def box27679_6_gram66 : Tree 12 := .split 2 0x54717341 3 4 (176164562960022) box27679_6_gram67 box27679_6_gram70
private theorem box27679_6_gram66_checked : box27679_6_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram64_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram66_run box27679_6_gram66_left_eq box27679_6_gram66_right_eq box27679_6_gram67_checked box27679_6_gram70_checked

def box27679_6_gram64 : Tree 12 := .split 7 0x8193b08398439143804370434031 1 7 (-117665792829966) box27679_6_gram65 box27679_6_gram66
private theorem box27679_6_gram64_checked : box27679_6_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram63_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram64_run box27679_6_gram64_left_eq box27679_6_gram64_right_eq box27679_6_gram65_checked box27679_6_gram66_checked

private def box27679_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram63_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_6_gram71_run0 : Option (Grid 12) := box27679_6_gram71_run0Rows.map Grid.ofRows
private theorem box27679_6_gram71_run0_eq : (box27679_6_gram63_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_6_gram71_run0 := by decide +kernel

private theorem box27679_6_gram71_run : box27679_6_gram63_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_6_gram71_run0 :=
  box27679_6_gram71_run0_eq

def box27679_6_gram71 : Tree 12 := .close 1 0x7043
private theorem box27679_6_gram71_checked : box27679_6_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram71_run (by decide +kernel)

def box27679_6_gram63 : Tree 12 := .split 1 0x7341 3 4 (186234353469029) box27679_6_gram64 box27679_6_gram71
private theorem box27679_6_gram63_checked : box27679_6_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram61_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram63_run box27679_6_gram63_left_eq box27679_6_gram63_right_eq box27679_6_gram64_checked box27679_6_gram71_checked

def box27679_6_gram61 : Tree 12 := .split 1 0xb384 1 7 (-134999481280930) box27679_6_gram62 box27679_6_gram63
theorem box27679_6_gram61_checked : box27679_6_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram61_run box27679_6_gram61_left_eq box27679_6_gram61_right_eq box27679_6_gram62_checked box27679_6_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
