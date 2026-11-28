module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

/-! # Gram checks for row 30597 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_15_gram59_run : box30597_15_gram58_left.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram58_left :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram58_left

private def box30597_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram58_left 0 0 1 2 (139078078831328) false).map Grid.toRows)
private def box30597_15_gram59_left : Option (Grid 12) := box30597_15_gram59_leftRows.map Grid.ofRows
private theorem box30597_15_gram59_left_eq : splitChild? row30597Orientation.signs box30597_15_gram58_left 0 0 1 2 (139078078831328) false = box30597_15_gram59_left := by decide +kernel

private def box30597_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram58_left 0 0 1 2 (139078078831328) true).map Grid.toRows)
private def box30597_15_gram59_right : Option (Grid 12) := box30597_15_gram59_rightRows.map Grid.ofRows
private theorem box30597_15_gram59_right_eq : splitChild? row30597Orientation.signs box30597_15_gram58_left 0 0 1 2 (139078078831328) true = box30597_15_gram59_right := by decide +kernel

private def box30597_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram59_left.bind (run row30597Orientation.signs 2 0x54717152))).map Grid.toRows)
private def box30597_15_gram60_run0 : Option (Grid 12) := box30597_15_gram60_run0Rows.map Grid.ofRows
private theorem box30597_15_gram60_run0_eq : (box30597_15_gram59_left.bind (run row30597Orientation.signs 2 0x54717152)) = box30597_15_gram60_run0 := by decide +kernel

private theorem box30597_15_gram60_run : box30597_15_gram59_left.bind (run row30597Orientation.signs 2 0x54717152) = box30597_15_gram60_run0 :=
  box30597_15_gram60_run0_eq

private def box30597_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram60_run0 0 0 1 10 (163518024036635) false).map Grid.toRows)
private def box30597_15_gram60_left : Option (Grid 12) := box30597_15_gram60_leftRows.map Grid.ofRows
private theorem box30597_15_gram60_left_eq : splitChild? row30597Orientation.signs box30597_15_gram60_run0 0 0 1 10 (163518024036635) false = box30597_15_gram60_left := by decide +kernel

private def box30597_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram60_run0 0 0 1 10 (163518024036635) true).map Grid.toRows)
private def box30597_15_gram60_right : Option (Grid 12) := box30597_15_gram60_rightRows.map Grid.ofRows
private theorem box30597_15_gram60_right_eq : splitChild? row30597Orientation.signs box30597_15_gram60_run0 0 0 1 10 (163518024036635) true = box30597_15_gram60_right := by decide +kernel

private theorem box30597_15_gram61_run : box30597_15_gram60_left.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram60_left :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram60_left

private def box30597_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram60_left 0 0 1 2 (125563395837799) false).map Grid.toRows)
private def box30597_15_gram61_left : Option (Grid 12) := box30597_15_gram61_leftRows.map Grid.ofRows
private theorem box30597_15_gram61_left_eq : splitChild? row30597Orientation.signs box30597_15_gram60_left 0 0 1 2 (125563395837799) false = box30597_15_gram61_left := by decide +kernel

private def box30597_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram60_left 0 0 1 2 (125563395837799) true).map Grid.toRows)
private def box30597_15_gram61_right : Option (Grid 12) := box30597_15_gram61_rightRows.map Grid.ofRows
private theorem box30597_15_gram61_right_eq : splitChild? row30597Orientation.signs box30597_15_gram60_left 0 0 1 2 (125563395837799) true = box30597_15_gram61_right := by decide +kernel

private def box30597_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram61_left.bind (run row30597Orientation.signs 26 0x9764b1a2b26153203120407664754275b1a25471b261637032706410a4754075a765a265b1a27152615270526052a251a6215021))).map Grid.toRows)
private def box30597_15_gram62_run0 : Option (Grid 12) := box30597_15_gram62_run0Rows.map Grid.ofRows
private theorem box30597_15_gram62_run0_eq : (box30597_15_gram61_left.bind (run row30597Orientation.signs 26 0x9764b1a2b26153203120407664754275b1a25471b261637032706410a4754075a765a265b1a27152615270526052a251a6215021)) = box30597_15_gram62_run0 := by decide +kernel

private theorem box30597_15_gram62_run : box30597_15_gram61_left.bind (run row30597Orientation.signs 26 0x9764b1a2b26153203120407664754275b1a25471b261637032706410a4754075a765a265b1a27152615270526052a251a6215021) = box30597_15_gram62_run0 :=
  box30597_15_gram62_run0_eq

private def box30597_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram62_run0 0 0 1 10 (155821218434501) false).map Grid.toRows)
private def box30597_15_gram62_left : Option (Grid 12) := box30597_15_gram62_leftRows.map Grid.ofRows
private theorem box30597_15_gram62_left_eq : splitChild? row30597Orientation.signs box30597_15_gram62_run0 0 0 1 10 (155821218434501) false = box30597_15_gram62_left := by decide +kernel

private def box30597_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram62_run0 0 0 1 10 (155821218434501) true).map Grid.toRows)
private def box30597_15_gram62_right : Option (Grid 12) := box30597_15_gram62_rightRows.map Grid.ofRows
private theorem box30597_15_gram62_right_eq : splitChild? row30597Orientation.signs box30597_15_gram62_run0 0 0 1 10 (155821218434501) true = box30597_15_gram62_right := by decide +kernel

private def box30597_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram62_left.bind (run row30597Orientation.signs 32 0x4120421040b99043b4a2b261b061b431b160316043b940b990b7b093b4a2b1a263b1b761b361b261b061903163213160635091b7b1a263b1b761b261b3215370b1a2b26161a57354b1a2b261a251a621a421))).map Grid.toRows)
private def box30597_15_gram63_run0 : Option (Grid 12) := box30597_15_gram63_run0Rows.map Grid.ofRows
private theorem box30597_15_gram63_run0_eq : (box30597_15_gram62_left.bind (run row30597Orientation.signs 32 0x4120421040b99043b4a2b261b061b431b160316043b940b990b7b093b4a2b1a263b1b761b361b261b061903163213160635091b7b1a263b1b761b261b3215370b1a2b26161a57354b1a2b261a251a621a421)) = box30597_15_gram63_run0 := by decide +kernel

private def box30597_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram63_run0.bind (run row30597Orientation.signs 9 0x4120421040b99043b4a2b261b061b431b160))).map Grid.toRows)
private def box30597_15_gram63_run32 : Option (Grid 12) := box30597_15_gram63_run32Rows.map Grid.ofRows
private theorem box30597_15_gram63_run32_eq : (box30597_15_gram63_run0.bind (run row30597Orientation.signs 9 0x4120421040b99043b4a2b261b061b431b160)) = box30597_15_gram63_run32 := by decide +kernel

private theorem box30597_15_gram63_run : box30597_15_gram62_left.bind (run row30597Orientation.signs 41 0x4120421040b99043b4a2b261b061b431b160316043b940b990b7b093b4a2b1a263b1b761b361b261b061903163213160635091b7b1a263b1b761b261b3215370b1a2b26161a57354b1a2b261a251a621a421) = box30597_15_gram63_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0x4120421040b99043b4a2b261b061b431b160316043b940b990b7b093b4a2b1a263b1b761b361b261b061903163213160635091b7b1a263b1b761b261b3215370b1a2b26161a57354b1a2b261a251a621a421 box30597_15_gram63_run0_eq (box30597_15_gram63_run32_eq)

def box30597_15_gram63 : Tree 12 := .close 41 0x4120421040b99043b4a2b261b061b431b160316043b940b990b7b093b4a2b1a263b1b761b361b261b061903163213160635091b7b1a263b1b761b261b3215370b1a2b26161a57354b1a2b261a251a621a421
private theorem box30597_15_gram63_checked : box30597_15_gram63.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram63_run (by decide +kernel)

private def box30597_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram62_right.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a061a6b086706370b1607354b0938063b1a263b1b361b2615341903163218670b1603160b093806363b1b361b061903163213160635091b7b1a263b1b761b261b321b1a2b261537061a57354b1a2a251a051a621))).map Grid.toRows)
private def box30597_15_gram64_run0 : Option (Grid 12) := box30597_15_gram64_run0Rows.map Grid.ofRows
private theorem box30597_15_gram64_run0_eq : (box30597_15_gram62_right.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a061a6b086706370b1607354b0938063b1a263b1b361b2615341903163218670b1603160b093806363b1b361b061903163213160635091b7b1a263b1b761b261b321b1a2b261537061a57354b1a2a251a051a621)) = box30597_15_gram64_run0 := by decide +kernel

private def box30597_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram64_run0.bind (run row30597Orientation.signs 14 0x70a8a765806363b1a061a6b086706370b1607354b0938063b1a263b1))).map Grid.toRows)
private def box30597_15_gram64_run32 : Option (Grid 12) := box30597_15_gram64_run32Rows.map Grid.ofRows
private theorem box30597_15_gram64_run32_eq : (box30597_15_gram64_run0.bind (run row30597Orientation.signs 14 0x70a8a765806363b1a061a6b086706370b1607354b0938063b1a263b1)) = box30597_15_gram64_run32 := by decide +kernel

private theorem box30597_15_gram64_run : box30597_15_gram62_right.bind (run row30597Orientation.signs 46 0x70a8a765806363b1a061a6b086706370b1607354b0938063b1a263b1b361b2615341903163218670b1603160b093806363b1b361b061903163213160635091b7b1a263b1b761b261b321b1a2b261537061a57354b1a2a251a051a621) = box30597_15_gram64_run32 :=
  run_from_eq row30597Orientation.signs 32 14 0x70a8a765806363b1a061a6b086706370b1607354b0938063b1a263b1b361b2615341903163218670b1603160b093806363b1b361b061903163213160635091b7b1a263b1b761b261b321b1a2b261537061a57354b1a2a251a051a621 box30597_15_gram64_run0_eq (box30597_15_gram64_run32_eq)

def box30597_15_gram64 : Tree 12 := .close 46 0x70a8a765806363b1a061a6b086706370b1607354b0938063b1a263b1b361b2615341903163218670b1603160b093806363b1b361b061903163213160635091b7b1a263b1b761b261b321b1a2b261537061a57354b1a2a251a051a621
private theorem box30597_15_gram64_checked : box30597_15_gram64.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram64_run (by decide +kernel)

def box30597_15_gram62 : Tree 12 := .split 26 0x9764b1a2b26153203120407664754275b1a25471b261637032706410a4754075a765a265b1a27152615270526052a251a6215021 1 10 (155821218434501) box30597_15_gram63 box30597_15_gram64
private theorem box30597_15_gram62_checked : box30597_15_gram62.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram62_run box30597_15_gram62_left_eq box30597_15_gram62_right_eq box30597_15_gram63_checked box30597_15_gram64_checked

private def box30597_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram61_right.bind (run row30597Orientation.signs 28 0x73a8a37073546371537063507354537097647354537031206475735464525471a75153703270732053207152615270526052a05150213210))).map Grid.toRows)
private def box30597_15_gram65_run0 : Option (Grid 12) := box30597_15_gram65_run0Rows.map Grid.ofRows
private theorem box30597_15_gram65_run0_eq : (box30597_15_gram61_right.bind (run row30597Orientation.signs 28 0x73a8a37073546371537063507354537097647354537031206475735464525471a75153703270732053207152615270526052a05150213210)) = box30597_15_gram65_run0 := by decide +kernel

private theorem box30597_15_gram65_run : box30597_15_gram61_right.bind (run row30597Orientation.signs 28 0x73a8a37073546371537063507354537097647354537031206475735464525471a75153703270732053207152615270526052a05150213210) = box30597_15_gram65_run0 :=
  box30597_15_gram65_run0_eq

private def box30597_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram65_run0 0 0 1 10 (155821218434501) false).map Grid.toRows)
private def box30597_15_gram65_left : Option (Grid 12) := box30597_15_gram65_leftRows.map Grid.ofRows
private theorem box30597_15_gram65_left_eq : splitChild? row30597Orientation.signs box30597_15_gram65_run0 0 0 1 10 (155821218434501) false = box30597_15_gram65_left := by decide +kernel

private def box30597_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram65_run0 0 0 1 10 (155821218434501) true).map Grid.toRows)
private def box30597_15_gram65_right : Option (Grid 12) := box30597_15_gram65_rightRows.map Grid.ofRows
private theorem box30597_15_gram65_right_eq : splitChild? row30597Orientation.signs box30597_15_gram65_run0 0 0 1 10 (155821218434501) true = box30597_15_gram65_right := by decide +kernel

private def box30597_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram65_left.bind (run row30597Orientation.signs 32 0xb7a0a780b76070a8a0b6a765b093806363b1b361b0619031a6b086706370b1603160913073a8b093806363b1b3619031a370316073a863b1b361a370637073a8a37073a8a37073a891b7b761b061a370b1a2a751a251a051a621))).map Grid.toRows)
private def box30597_15_gram66_run0 : Option (Grid 12) := box30597_15_gram66_run0Rows.map Grid.ofRows
private theorem box30597_15_gram66_run0_eq : (box30597_15_gram65_left.bind (run row30597Orientation.signs 32 0xb7a0a780b76070a8a0b6a765b093806363b1b361b0619031a6b086706370b1603160913073a8b093806363b1b3619031a370316073a863b1b361a370637073a8a37073a8a37073a891b7b761b061a370b1a2a751a251a051a621)) = box30597_15_gram66_run0 := by decide +kernel

private def box30597_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram66_run0.bind (run row30597Orientation.signs 13 0xb7a0a780b76070a8a0b6a765b093806363b1b361b0619031a6b0))).map Grid.toRows)
private def box30597_15_gram66_run32 : Option (Grid 12) := box30597_15_gram66_run32Rows.map Grid.ofRows
private theorem box30597_15_gram66_run32_eq : (box30597_15_gram66_run0.bind (run row30597Orientation.signs 13 0xb7a0a780b76070a8a0b6a765b093806363b1b361b0619031a6b0)) = box30597_15_gram66_run32 := by decide +kernel

private theorem box30597_15_gram66_run : box30597_15_gram65_left.bind (run row30597Orientation.signs 45 0xb7a0a780b76070a8a0b6a765b093806363b1b361b0619031a6b086706370b1603160913073a8b093806363b1b3619031a370316073a863b1b361a370637073a8a37073a8a37073a891b7b761b061a370b1a2a751a251a051a621) = box30597_15_gram66_run32 :=
  run_from_eq row30597Orientation.signs 32 13 0xb7a0a780b76070a8a0b6a765b093806363b1b361b0619031a6b086706370b1603160913073a8b093806363b1b3619031a370316073a863b1b361a370637073a8a37073a8a37073a891b7b761b061a370b1a2a751a251a051a621 box30597_15_gram66_run0_eq (box30597_15_gram66_run32_eq)

def box30597_15_gram66 : Tree 12 := .close 45 0xb7a0a780b76070a8a0b6a765b093806363b1b361b0619031a6b086706370b1603160913073a8b093806363b1b3619031a370316073a863b1b361a370637073a8a37073a8a37073a891b7b761b061a370b1a2a751a251a051a621
private theorem box30597_15_gram66_checked : box30597_15_gram66.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram66_run (by decide +kernel)

private def box30597_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram65_right.bind (run row30597Orientation.signs 32 0xa762a261a6b0a78070a8a0b6b093806363b1b361903186706370b1603160913073a891b3b093806363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370))).map Grid.toRows)
private def box30597_15_gram67_run0 : Option (Grid 12) := box30597_15_gram67_run0Rows.map Grid.ofRows
private theorem box30597_15_gram67_run0_eq : (box30597_15_gram65_right.bind (run row30597Orientation.signs 32 0xa762a261a6b0a78070a8a0b6b093806363b1b361903186706370b1603160913073a891b3b093806363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370)) = box30597_15_gram67_run0 := by decide +kernel

private def box30597_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram67_run0.bind (run row30597Orientation.signs 10 0xa762a261a6b0a78070a8a0b6b093806363b1b361))).map Grid.toRows)
private def box30597_15_gram67_run32 : Option (Grid 12) := box30597_15_gram67_run32Rows.map Grid.ofRows
private theorem box30597_15_gram67_run32_eq : (box30597_15_gram67_run0.bind (run row30597Orientation.signs 10 0xa762a261a6b0a78070a8a0b6b093806363b1b361)) = box30597_15_gram67_run32 := by decide +kernel

private theorem box30597_15_gram67_run : box30597_15_gram65_right.bind (run row30597Orientation.signs 42 0xa762a261a6b0a78070a8a0b6b093806363b1b361903186706370b1603160913073a891b3b093806363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370) = box30597_15_gram67_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0xa762a261a6b0a78070a8a0b6b093806363b1b361903186706370b1603160913073a891b3b093806363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370 box30597_15_gram67_run0_eq (box30597_15_gram67_run32_eq)

def box30597_15_gram67 : Tree 12 := .close 42 0xa762a261a6b0a78070a8a0b6b093806363b1b361903186706370b1603160913073a891b3b093806363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370
private theorem box30597_15_gram67_checked : box30597_15_gram67.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram67_run (by decide +kernel)

def box30597_15_gram65 : Tree 12 := .split 28 0x73a8a37073546371537063507354537097647354537031206475735464525471a75153703270732053207152615270526052a05150213210 1 10 (155821218434501) box30597_15_gram66 box30597_15_gram67
private theorem box30597_15_gram65_checked : box30597_15_gram65.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram65_run box30597_15_gram65_left_eq box30597_15_gram65_right_eq box30597_15_gram66_checked box30597_15_gram67_checked

def box30597_15_gram61 : Tree 12 := .split 0 0x0 1 2 (125563395837799) box30597_15_gram62 box30597_15_gram65
private theorem box30597_15_gram61_checked : box30597_15_gram61.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram61_run box30597_15_gram61_left_eq box30597_15_gram61_right_eq box30597_15_gram62_checked box30597_15_gram65_checked

private theorem box30597_15_gram68_run : box30597_15_gram60_right.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram60_right :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram60_right

private def box30597_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram60_right 0 0 1 2 (125563395837799) false).map Grid.toRows)
private def box30597_15_gram68_left : Option (Grid 12) := box30597_15_gram68_leftRows.map Grid.ofRows
private theorem box30597_15_gram68_left_eq : splitChild? row30597Orientation.signs box30597_15_gram60_right 0 0 1 2 (125563395837799) false = box30597_15_gram68_left := by decide +kernel

private def box30597_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram60_right 0 0 1 2 (125563395837799) true).map Grid.toRows)
private def box30597_15_gram68_right : Option (Grid 12) := box30597_15_gram68_rightRows.map Grid.ofRows
private theorem box30597_15_gram68_right_eq : splitChild? row30597Orientation.signs box30597_15_gram60_right 0 0 1 2 (125563395837799) true = box30597_15_gram68_right := by decide +kernel

private def box30597_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram68_left.bind (run row30597Orientation.signs 20 0x9764b471b76153203120407664754275b1a2547163703270641040757152615270526052a2515021))).map Grid.toRows)
private def box30597_15_gram69_run0 : Option (Grid 12) := box30597_15_gram69_run0Rows.map Grid.ofRows
private theorem box30597_15_gram69_run0_eq : (box30597_15_gram68_left.bind (run row30597Orientation.signs 20 0x9764b471b76153203120407664754275b1a2547163703270641040757152615270526052a2515021)) = box30597_15_gram69_run0 := by decide +kernel

private theorem box30597_15_gram69_run : box30597_15_gram68_left.bind (run row30597Orientation.signs 20 0x9764b471b76153203120407664754275b1a2547163703270641040757152615270526052a2515021) = box30597_15_gram69_run0 :=
  box30597_15_gram69_run0_eq

private def box30597_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram69_run0 0 0 1 10 (171214829638769) false).map Grid.toRows)
private def box30597_15_gram69_left : Option (Grid 12) := box30597_15_gram69_leftRows.map Grid.ofRows
private theorem box30597_15_gram69_left_eq : splitChild? row30597Orientation.signs box30597_15_gram69_run0 0 0 1 10 (171214829638769) false = box30597_15_gram69_left := by decide +kernel

private def box30597_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram69_run0 0 0 1 10 (171214829638769) true).map Grid.toRows)
private def box30597_15_gram69_right : Option (Grid 12) := box30597_15_gram69_rightRows.map Grid.ofRows
private theorem box30597_15_gram69_right_eq : splitChild? row30597Orientation.signs box30597_15_gram69_run0 0 0 1 10 (171214829638769) true = box30597_15_gram69_right := by decide +kernel

private def box30597_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram69_left.bind (run row30597Orientation.signs 32 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a891b6b0938063b4a2b1a263b1b361b261b061b431903186706370b160316096309130a32043b973a891b7b0938063b1a263b1b761b361b2613261b06190318670637031609130a32091b773548063b1a263b1b761b261326163215370316063507354b1a263b1b261b32153707354b1a2b26153707354b1a2a751a251a051a621))).map Grid.toRows)
private def box30597_15_gram70_run0 : Option (Grid 12) := box30597_15_gram70_run0Rows.map Grid.ofRows
private theorem box30597_15_gram70_run0_eq : (box30597_15_gram69_left.bind (run row30597Orientation.signs 32 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a891b6b0938063b4a2b1a263b1b361b261b061b431903186706370b160316096309130a32043b973a891b7b0938063b1a263b1b761b361b2613261b06190318670637031609130a32091b773548063b1a263b1b761b261326163215370316063507354b1a263b1b261b32153707354b1a2b26153707354b1a2a751a251a051a621)) = box30597_15_gram70_run0 := by decide +kernel

private def box30597_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram70_run0.bind (run row30597Orientation.signs 32 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a891b6b0938063b4a2b1a263b1b361b261b061b431903186706370b160316096309130a32043b973a891b7b0938063b1a263b1b761b361b2613261b06190318670))).map Grid.toRows)
private def box30597_15_gram70_run32 : Option (Grid 12) := box30597_15_gram70_run32Rows.map Grid.ofRows
private theorem box30597_15_gram70_run32_eq : (box30597_15_gram70_run0.bind (run row30597Orientation.signs 32 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a891b6b0938063b4a2b1a263b1b361b261b061b431903186706370b160316096309130a32043b973a891b7b0938063b1a263b1b761b361b2613261b06190318670)) = box30597_15_gram70_run32 := by decide +kernel

private def box30597_15_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram70_run32.bind (run row30597Orientation.signs 27 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a8))).map Grid.toRows)
private def box30597_15_gram70_run64 : Option (Grid 12) := box30597_15_gram70_run64Rows.map Grid.ofRows
private theorem box30597_15_gram70_run64_eq : (box30597_15_gram70_run32.bind (run row30597Orientation.signs 27 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a8)) = box30597_15_gram70_run64 := by decide +kernel

private theorem box30597_15_gram70_run : box30597_15_gram69_left.bind (run row30597Orientation.signs 91 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a891b6b0938063b4a2b1a263b1b361b261b061b431903186706370b160316096309130a32043b973a891b7b0938063b1a263b1b761b361b2613261b06190318670637031609130a32091b773548063b1a263b1b761b261326163215370316063507354b1a263b1b261b32153707354b1a2b26153707354b1a2a751a251a051a621) = box30597_15_gram70_run64 :=
  run_from_eq row30597Orientation.signs 32 59 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a891b6b0938063b4a2b1a263b1b361b261b061b431903186706370b160316096309130a32043b973a891b7b0938063b1a263b1b761b361b2613261b06190318670637031609130a32091b773548063b1a263b1b761b261326163215370316063507354b1a263b1b261b32153707354b1a2b26153707354b1a2a751a251a051a621 box30597_15_gram70_run0_eq (run_from_eq row30597Orientation.signs 32 27 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a891b6b0938063b4a2b1a263b1b361b261b061b431903186706370b160316096309130a32043b973a891b7b0938063b1a263b1b761b361b2613261b06190318670 box30597_15_gram70_run32_eq (box30597_15_gram70_run64_eq))

def box30597_15_gram70 : Tree 12 := .close 91 0x714040b990b870a880a7a76598b3b0938063b4a263b1b361b261b061b4319031a6b0b8a0a780b87086706370b760b160316043b973a891b6b0938063b4a2b1a263b1b361b261b061b431903186706370b160316096309130a32043b973a891b7b0938063b1a263b1b761b361b2613261b06190318670637031609130a32091b773548063b1a263b1b761b261326163215370316063507354b1a263b1b261b32153707354b1a2b26153707354b1a2a751a251a051a621
private theorem box30597_15_gram70_checked : box30597_15_gram70.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram70_run (by decide +kernel)

private def box30597_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram69_right.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b08670b1603160b09380639043b1a263b1b361b26186706370b160316043b973a8b0938063b4a263b1a471b361b2619031a7808670637031609130a32073a891b78063b1a263b1b761b2613261867063703160a32032108063b1a263b1b261632131606350b1a263b1b261b321537073a8b1a2b261a320b1a2a751a451a251a051a621))).map Grid.toRows)
private def box30597_15_gram71_run0 : Option (Grid 12) := box30597_15_gram71_run0Rows.map Grid.ofRows
private theorem box30597_15_gram71_run0_eq : (box30597_15_gram69_right.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b08670b1603160b09380639043b1a263b1b361b26186706370b160316043b973a8b0938063b4a263b1a471b361b2619031a7808670637031609130a32073a891b78063b1a263b1b761b2613261867063703160a32032108063b1a263b1b261632131606350b1a263b1b261b321537073a8b1a2b261a320b1a2a751a451a251a051a621)) = box30597_15_gram71_run0 := by decide +kernel

private def box30597_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram71_run0.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b08670b1603160b09380639043b1a263b1b361b26186706370b160316043b973a8b0938063b4a263b1a471b361b2619031a7808670637031609130a32073a891b78063))).map Grid.toRows)
private def box30597_15_gram71_run32 : Option (Grid 12) := box30597_15_gram71_run32Rows.map Grid.ofRows
private theorem box30597_15_gram71_run32_eq : (box30597_15_gram71_run0.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b08670b1603160b09380639043b1a263b1b361b26186706370b160316043b973a8b0938063b4a263b1a471b361b2619031a7808670637031609130a32073a891b78063)) = box30597_15_gram71_run32 := by decide +kernel

private def box30597_15_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram71_run32.bind (run row30597Orientation.signs 6 0x70a8a765806363b1a6b08670))).map Grid.toRows)
private def box30597_15_gram71_run64 : Option (Grid 12) := box30597_15_gram71_run64Rows.map Grid.ofRows
private theorem box30597_15_gram71_run64_eq : (box30597_15_gram71_run32.bind (run row30597Orientation.signs 6 0x70a8a765806363b1a6b08670)) = box30597_15_gram71_run64 := by decide +kernel

private theorem box30597_15_gram71_run : box30597_15_gram69_right.bind (run row30597Orientation.signs 70 0x70a8a765806363b1a6b08670b1603160b09380639043b1a263b1b361b26186706370b160316043b973a8b0938063b4a263b1a471b361b2619031a7808670637031609130a32073a891b78063b1a263b1b761b2613261867063703160a32032108063b1a263b1b261632131606350b1a263b1b261b321537073a8b1a2b261a320b1a2a751a451a251a051a621) = box30597_15_gram71_run64 :=
  run_from_eq row30597Orientation.signs 32 38 0x70a8a765806363b1a6b08670b1603160b09380639043b1a263b1b361b26186706370b160316043b973a8b0938063b4a263b1a471b361b2619031a7808670637031609130a32073a891b78063b1a263b1b761b2613261867063703160a32032108063b1a263b1b261632131606350b1a263b1b261b321537073a8b1a2b261a320b1a2a751a451a251a051a621 box30597_15_gram71_run0_eq (run_from_eq row30597Orientation.signs 32 6 0x70a8a765806363b1a6b08670b1603160b09380639043b1a263b1b361b26186706370b160316043b973a8b0938063b4a263b1a471b361b2619031a7808670637031609130a32073a891b78063 box30597_15_gram71_run32_eq (box30597_15_gram71_run64_eq))

def box30597_15_gram71 : Tree 12 := .close 70 0x70a8a765806363b1a6b08670b1603160b09380639043b1a263b1b361b26186706370b160316043b973a8b0938063b4a263b1a471b361b2619031a7808670637031609130a32073a891b78063b1a263b1b761b2613261867063703160a32032108063b1a263b1b261632131606350b1a263b1b261b321537073a8b1a2b261a320b1a2a751a451a251a051a621
private theorem box30597_15_gram71_checked : box30597_15_gram71.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram71_run (by decide +kernel)

def box30597_15_gram69 : Tree 12 := .split 20 0x9764b471b76153203120407664754275b1a2547163703270641040757152615270526052a2515021 1 10 (171214829638769) box30597_15_gram70 box30597_15_gram71
private theorem box30597_15_gram69_checked : box30597_15_gram69.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram69_run box30597_15_gram69_left_eq box30597_15_gram69_right_eq box30597_15_gram70_checked box30597_15_gram71_checked

private def box30597_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram68_right.bind (run row30597Orientation.signs 25 0x73a8a37073a8a37073a86371a370635073a8a370537073a8a32053203120a75132707152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_15_gram72_run0 : Option (Grid 12) := box30597_15_gram72_run0Rows.map Grid.ofRows
private theorem box30597_15_gram72_run0_eq : (box30597_15_gram68_right.bind (run row30597Orientation.signs 25 0x73a8a37073a8a37073a86371a370635073a8a370537073a8a32053203120a75132707152615270526052a251a05150213210)) = box30597_15_gram72_run0 := by decide +kernel

private theorem box30597_15_gram72_run : box30597_15_gram68_right.bind (run row30597Orientation.signs 25 0x73a8a37073a8a37073a86371a370635073a8a370537073a8a32053203120a75132707152615270526052a251a05150213210) = box30597_15_gram72_run0 :=
  box30597_15_gram72_run0_eq

private def box30597_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram72_run0 0 0 1 10 (171214829638769) false).map Grid.toRows)
private def box30597_15_gram72_left : Option (Grid 12) := box30597_15_gram72_leftRows.map Grid.ofRows
private theorem box30597_15_gram72_left_eq : splitChild? row30597Orientation.signs box30597_15_gram72_run0 0 0 1 10 (171214829638769) false = box30597_15_gram72_left := by decide +kernel

private def box30597_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram72_run0 0 0 1 10 (171214829638769) true).map Grid.toRows)
private def box30597_15_gram72_right : Option (Grid 12) := box30597_15_gram72_rightRows.map Grid.ofRows
private theorem box30597_15_gram72_right_eq : splitChild? row30597Orientation.signs box30597_15_gram72_run0 0 0 1 10 (171214829638769) true = box30597_15_gram72_right := by decide +kernel

private def box30597_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram72_left.bind (run row30597Orientation.signs 32 0xb0a6a086a675b0938063a67263b1b361a0619031a6b0a78086706370b16073a870a880a791b3b0938063914363b14371b3619031a7808670a37063707360316073a891b3806363b1b361a37063707360316073a863b1b361b061a370637073a8b1a2a751a251a051a370))).map Grid.toRows)
private def box30597_15_gram73_run0 : Option (Grid 12) := box30597_15_gram73_run0Rows.map Grid.ofRows
private theorem box30597_15_gram73_run0_eq : (box30597_15_gram72_left.bind (run row30597Orientation.signs 32 0xb0a6a086a675b0938063a67263b1b361a0619031a6b0a78086706370b16073a870a880a791b3b0938063914363b14371b3619031a7808670a37063707360316073a891b3806363b1b361a37063707360316073a863b1b361b061a370637073a8b1a2a751a251a051a370)) = box30597_15_gram73_run0 := by decide +kernel

private def box30597_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram73_run0.bind (run row30597Orientation.signs 21 0xb0a6a086a675b0938063a67263b1b361a0619031a6b0a78086706370b16073a870a880a791b3b0938063))).map Grid.toRows)
private def box30597_15_gram73_run32 : Option (Grid 12) := box30597_15_gram73_run32Rows.map Grid.ofRows
private theorem box30597_15_gram73_run32_eq : (box30597_15_gram73_run0.bind (run row30597Orientation.signs 21 0xb0a6a086a675b0938063a67263b1b361a0619031a6b0a78086706370b16073a870a880a791b3b0938063)) = box30597_15_gram73_run32 := by decide +kernel

private theorem box30597_15_gram73_run : box30597_15_gram72_left.bind (run row30597Orientation.signs 53 0xb0a6a086a675b0938063a67263b1b361a0619031a6b0a78086706370b16073a870a880a791b3b0938063914363b14371b3619031a7808670a37063707360316073a891b3806363b1b361a37063707360316073a863b1b361b061a370637073a8b1a2a751a251a051a370) = box30597_15_gram73_run32 :=
  run_from_eq row30597Orientation.signs 32 21 0xb0a6a086a675b0938063a67263b1b361a0619031a6b0a78086706370b16073a870a880a791b3b0938063914363b14371b3619031a7808670a37063707360316073a891b3806363b1b361a37063707360316073a863b1b361b061a370637073a8b1a2a751a251a051a370 box30597_15_gram73_run0_eq (box30597_15_gram73_run32_eq)

def box30597_15_gram73 : Tree 12 := .close 53 0xb0a6a086a675b0938063a67263b1b361a0619031a6b0a78086706370b16073a870a880a791b3b0938063914363b14371b3619031a7808670a37063707360316073a891b3806363b1b361a37063707360316073a863b1b361b061a370637073a8b1a2a751a251a051a370
private theorem box30597_15_gram73_checked : box30597_15_gram73.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram73_run (by decide +kernel)

private def box30597_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram72_right.bind (run row30597Orientation.signs 32 0xa675a6b0a78070a880a7b093806363b1b3619031a78086706370b1603160913073a891b3b093806363b1b3619031a3707360316091b363b1b3616370316073a863b1b361a3706370317073a880a7b1a2a762a751a251a051a621))).map Grid.toRows)
private def box30597_15_gram74_run0 : Option (Grid 12) := box30597_15_gram74_run0Rows.map Grid.ofRows
private theorem box30597_15_gram74_run0_eq : (box30597_15_gram72_right.bind (run row30597Orientation.signs 32 0xa675a6b0a78070a880a7b093806363b1b3619031a78086706370b1603160913073a891b3b093806363b1b3619031a3707360316091b363b1b3616370316073a863b1b361a3706370317073a880a7b1a2a762a751a251a051a621)) = box30597_15_gram74_run0 := by decide +kernel

private def box30597_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram74_run0.bind (run row30597Orientation.signs 13 0xa675a6b0a78070a880a7b093806363b1b3619031a78086706370))).map Grid.toRows)
private def box30597_15_gram74_run32 : Option (Grid 12) := box30597_15_gram74_run32Rows.map Grid.ofRows
private theorem box30597_15_gram74_run32_eq : (box30597_15_gram74_run0.bind (run row30597Orientation.signs 13 0xa675a6b0a78070a880a7b093806363b1b3619031a78086706370)) = box30597_15_gram74_run32 := by decide +kernel

private theorem box30597_15_gram74_run : box30597_15_gram72_right.bind (run row30597Orientation.signs 45 0xa675a6b0a78070a880a7b093806363b1b3619031a78086706370b1603160913073a891b3b093806363b1b3619031a3707360316091b363b1b3616370316073a863b1b361a3706370317073a880a7b1a2a762a751a251a051a621) = box30597_15_gram74_run32 :=
  run_from_eq row30597Orientation.signs 32 13 0xa675a6b0a78070a880a7b093806363b1b3619031a78086706370b1603160913073a891b3b093806363b1b3619031a3707360316091b363b1b3616370316073a863b1b361a3706370317073a880a7b1a2a762a751a251a051a621 box30597_15_gram74_run0_eq (box30597_15_gram74_run32_eq)

def box30597_15_gram74 : Tree 12 := .close 45 0xa675a6b0a78070a880a7b093806363b1b3619031a78086706370b1603160913073a891b3b093806363b1b3619031a3707360316091b363b1b3616370316073a863b1b361a3706370317073a880a7b1a2a762a751a251a051a621
private theorem box30597_15_gram74_checked : box30597_15_gram74.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram74_run (by decide +kernel)

def box30597_15_gram72 : Tree 12 := .split 25 0x73a8a37073a8a37073a86371a370635073a8a370537073a8a32053203120a75132707152615270526052a251a05150213210 1 10 (171214829638769) box30597_15_gram73 box30597_15_gram74
private theorem box30597_15_gram72_checked : box30597_15_gram72.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram72_run box30597_15_gram72_left_eq box30597_15_gram72_right_eq box30597_15_gram73_checked box30597_15_gram74_checked

def box30597_15_gram68 : Tree 12 := .split 0 0x0 1 2 (125563395837799) box30597_15_gram69 box30597_15_gram72
private theorem box30597_15_gram68_checked : box30597_15_gram68.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram68_run box30597_15_gram68_left_eq box30597_15_gram68_right_eq box30597_15_gram69_checked box30597_15_gram72_checked

def box30597_15_gram60 : Tree 12 := .split 2 0x54717152 1 10 (163518024036635) box30597_15_gram61 box30597_15_gram68
private theorem box30597_15_gram60_checked : box30597_15_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram60_run box30597_15_gram60_left_eq box30597_15_gram60_right_eq box30597_15_gram61_checked box30597_15_gram68_checked

private def box30597_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram59_right.bind (run row30597Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30597_15_gram75_run0 : Option (Grid 12) := box30597_15_gram75_run0Rows.map Grid.ofRows
private theorem box30597_15_gram75_run0_eq : (box30597_15_gram59_right.bind (run row30597Orientation.signs 1 0x3120)) = box30597_15_gram75_run0 := by decide +kernel

private theorem box30597_15_gram75_run : box30597_15_gram59_right.bind (run row30597Orientation.signs 1 0x3120) = box30597_15_gram75_run0 :=
  box30597_15_gram75_run0_eq

private def box30597_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram75_run0 0 0 1 10 (163518024036635) false).map Grid.toRows)
private def box30597_15_gram75_left : Option (Grid 12) := box30597_15_gram75_leftRows.map Grid.ofRows
private theorem box30597_15_gram75_left_eq : splitChild? row30597Orientation.signs box30597_15_gram75_run0 0 0 1 10 (163518024036635) false = box30597_15_gram75_left := by decide +kernel

private def box30597_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram75_run0 0 0 1 10 (163518024036635) true).map Grid.toRows)
private def box30597_15_gram75_right : Option (Grid 12) := box30597_15_gram75_rightRows.map Grid.ofRows
private theorem box30597_15_gram75_right_eq : splitChild? row30597Orientation.signs box30597_15_gram75_run0 0 0 1 10 (163518024036635) true = box30597_15_gram75_right := by decide +kernel

private theorem box30597_15_gram76_run : box30597_15_gram75_left.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram75_left :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram75_left

private def box30597_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram75_left 0 0 1 2 (152592761824857) false).map Grid.toRows)
private def box30597_15_gram76_left : Option (Grid 12) := box30597_15_gram76_leftRows.map Grid.ofRows
private theorem box30597_15_gram76_left_eq : splitChild? row30597Orientation.signs box30597_15_gram75_left 0 0 1 2 (152592761824857) false = box30597_15_gram76_left := by decide +kernel

private def box30597_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram75_left 0 0 1 2 (152592761824857) true).map Grid.toRows)
private def box30597_15_gram76_right : Option (Grid 12) := box30597_15_gram76_rightRows.map Grid.ofRows
private theorem box30597_15_gram76_right_eq : splitChild? row30597Orientation.signs box30597_15_gram75_left 0 0 1 2 (152592761824857) true = box30597_15_gram76_right := by decide +kernel

private def box30597_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram76_left.bind (run row30597Orientation.signs 32 0x706363b1b160316073a8a387b09363b1b371a37173619031316073a891b363b1b371a3707360316063b1b371317073a8a370637073a863716351a370537073a8a370312073545471b761b061a751537032705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_15_gram77_run0 : Option (Grid 12) := box30597_15_gram77_run0Rows.map Grid.ofRows
private theorem box30597_15_gram77_run0_eq : (box30597_15_gram76_left.bind (run row30597Orientation.signs 32 0x706363b1b160316073a8a387b09363b1b371a37173619031316073a891b363b1b371a3707360316063b1b371317073a8a370637073a863716351a370537073a8a370312073545471b761b061a751537032705310b1a27152615270526052a251a0515021)) = box30597_15_gram77_run0 := by decide +kernel

private def box30597_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram77_run0.bind (run row30597Orientation.signs 18 0x706363b1b160316073a8a387b09363b1b371a37173619031316073a891b363b1b371a370))).map Grid.toRows)
private def box30597_15_gram77_run32 : Option (Grid 12) := box30597_15_gram77_run32Rows.map Grid.ofRows
private theorem box30597_15_gram77_run32_eq : (box30597_15_gram77_run0.bind (run row30597Orientation.signs 18 0x706363b1b160316073a8a387b09363b1b371a37173619031316073a891b363b1b371a370)) = box30597_15_gram77_run32 := by decide +kernel

private theorem box30597_15_gram77_run : box30597_15_gram76_left.bind (run row30597Orientation.signs 50 0x706363b1b160316073a8a387b09363b1b371a37173619031316073a891b363b1b371a3707360316063b1b371317073a8a370637073a863716351a370537073a8a370312073545471b761b061a751537032705310b1a27152615270526052a251a0515021) = box30597_15_gram77_run32 :=
  run_from_eq row30597Orientation.signs 32 18 0x706363b1b160316073a8a387b09363b1b371a37173619031316073a891b363b1b371a3707360316063b1b371317073a8a370637073a863716351a370537073a8a370312073545471b761b061a751537032705310b1a27152615270526052a251a0515021 box30597_15_gram77_run0_eq (box30597_15_gram77_run32_eq)

def box30597_15_gram77 : Tree 12 := .close 50 0x706363b1b160316073a8a387b09363b1b371a37173619031316073a891b363b1b371a3707360316063b1b371317073a8a370637073a863716351a370537073a8a370312073545471b761b061a751537032705310b1a27152615270526052a251a0515021
private theorem box30597_15_gram77_checked : box30597_15_gram77.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram77_run (by decide +kernel)

private def box30597_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram76_right.bind (run row30597Orientation.signs 32 0xb083806363b1b871b3716371b761b061b12073a8b083b8718671b3718061a370317073a881a78175a37085a773545471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_15_gram78_run0 : Option (Grid 12) := box30597_15_gram78_run0Rows.map Grid.ofRows
private theorem box30597_15_gram78_run0_eq : (box30597_15_gram76_right.bind (run row30597Orientation.signs 32 0xb083806363b1b871b3716371b761b061b12073a8b083b8718671b3718061a370317073a881a78175a37085a773545471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_15_gram78_run0 := by decide +kernel

private def box30597_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram78_run0.bind (run row30597Orientation.signs 4 0xb083806363b1b871))).map Grid.toRows)
private def box30597_15_gram78_run32 : Option (Grid 12) := box30597_15_gram78_run32Rows.map Grid.ofRows
private theorem box30597_15_gram78_run32_eq : (box30597_15_gram78_run0.bind (run row30597Orientation.signs 4 0xb083806363b1b871)) = box30597_15_gram78_run32 := by decide +kernel

private theorem box30597_15_gram78_run : box30597_15_gram76_right.bind (run row30597Orientation.signs 36 0xb083806363b1b871b3716371b761b061b12073a8b083b8718671b3718061a370317073a881a78175a37085a773545471b761a75153705310b1a27152615270526052a251a0515021) = box30597_15_gram78_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xb083806363b1b871b3716371b761b061b12073a8b083b8718671b3718061a370317073a881a78175a37085a773545471b761a75153705310b1a27152615270526052a251a0515021 box30597_15_gram78_run0_eq (box30597_15_gram78_run32_eq)

def box30597_15_gram78 : Tree 12 := .close 36 0xb083806363b1b871b3716371b761b061b12073a8b083b8718671b3718061a370317073a881a78175a37085a773545471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_15_gram78_checked : box30597_15_gram78.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram78_run (by decide +kernel)

def box30597_15_gram76 : Tree 12 := .split 0 0x0 1 2 (152592761824857) box30597_15_gram77 box30597_15_gram78
private theorem box30597_15_gram76_checked : box30597_15_gram76.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram76_run box30597_15_gram76_left_eq box30597_15_gram76_right_eq box30597_15_gram77_checked box30597_15_gram78_checked

private theorem box30597_15_gram79_run : box30597_15_gram75_right.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram75_right :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram75_right

private def box30597_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram75_right 0 0 1 2 (152592761824857) false).map Grid.toRows)
private def box30597_15_gram79_left : Option (Grid 12) := box30597_15_gram79_leftRows.map Grid.ofRows
private theorem box30597_15_gram79_left_eq : splitChild? row30597Orientation.signs box30597_15_gram75_right 0 0 1 2 (152592761824857) false = box30597_15_gram79_left := by decide +kernel

private def box30597_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram75_right 0 0 1 2 (152592761824857) true).map Grid.toRows)
private def box30597_15_gram79_right : Option (Grid 12) := box30597_15_gram79_rightRows.map Grid.ofRows
private theorem box30597_15_gram79_right_eq : splitChild? row30597Orientation.signs box30597_15_gram75_right 0 0 1 2 (152592761824857) true = box30597_15_gram79_right := by decide +kernel

private def box30597_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram79_left.bind (run row30597Orientation.signs 22 0x73a8a37073a863716351a370537073a8a370312073545471a7515370327053107152615270526052a0515021))).map Grid.toRows)
private def box30597_15_gram80_run0 : Option (Grid 12) := box30597_15_gram80_run0Rows.map Grid.ofRows
private theorem box30597_15_gram80_run0_eq : (box30597_15_gram79_left.bind (run row30597Orientation.signs 22 0x73a8a37073a863716351a370537073a8a370312073545471a7515370327053107152615270526052a0515021)) = box30597_15_gram80_run0 := by decide +kernel

private theorem box30597_15_gram80_run : box30597_15_gram79_left.bind (run row30597Orientation.signs 22 0x73a8a37073a863716351a370537073a8a370312073545471a7515370327053107152615270526052a0515021) = box30597_15_gram80_run0 :=
  box30597_15_gram80_run0_eq

private def box30597_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram80_run0 0 0 1 10 (171214829638769) false).map Grid.toRows)
private def box30597_15_gram80_left : Option (Grid 12) := box30597_15_gram80_leftRows.map Grid.ofRows
private theorem box30597_15_gram80_left_eq : splitChild? row30597Orientation.signs box30597_15_gram80_run0 0 0 1 10 (171214829638769) false = box30597_15_gram80_left := by decide +kernel

private def box30597_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram80_run0 0 0 1 10 (171214829638769) true).map Grid.toRows)
private def box30597_15_gram80_right : Option (Grid 12) := box30597_15_gram80_rightRows.map Grid.ofRows
private theorem box30597_15_gram80_right_eq : splitChild? row30597Orientation.signs box30597_15_gram80_run0 0 0 1 10 (171214829638769) true = box30597_15_gram80_right := by decide +kernel

private def box30597_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram80_left.bind (run row30597Orientation.signs 32 0x63b16370b17061703170b7607360716073a870a8a387b073806373b163b18671b371a371316073a881a781a563b1b371b761a37063703170816073a885a780a7b1a2b0a2a751a251a051a370))).map Grid.toRows)
private def box30597_15_gram81_run0 : Option (Grid 12) := box30597_15_gram81_run0Rows.map Grid.ofRows
private theorem box30597_15_gram81_run0_eq : (box30597_15_gram80_left.bind (run row30597Orientation.signs 32 0x63b16370b17061703170b7607360716073a870a8a387b073806373b163b18671b371a371316073a881a781a563b1b371b761a37063703170816073a885a780a7b1a2b0a2a751a251a051a370)) = box30597_15_gram81_run0 := by decide +kernel

private def box30597_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram81_run0.bind (run row30597Orientation.signs 6 0x63b16370b17061703170b760))).map Grid.toRows)
private def box30597_15_gram81_run32 : Option (Grid 12) := box30597_15_gram81_run32Rows.map Grid.ofRows
private theorem box30597_15_gram81_run32_eq : (box30597_15_gram81_run0.bind (run row30597Orientation.signs 6 0x63b16370b17061703170b760)) = box30597_15_gram81_run32 := by decide +kernel

private theorem box30597_15_gram81_run : box30597_15_gram80_left.bind (run row30597Orientation.signs 38 0x63b16370b17061703170b7607360716073a870a8a387b073806373b163b18671b371a371316073a881a781a563b1b371b761a37063703170816073a885a780a7b1a2b0a2a751a251a051a370) = box30597_15_gram81_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0x63b16370b17061703170b7607360716073a870a8a387b073806373b163b18671b371a371316073a881a781a563b1b371b761a37063703170816073a885a780a7b1a2b0a2a751a251a051a370 box30597_15_gram81_run0_eq (box30597_15_gram81_run32_eq)

def box30597_15_gram81 : Tree 12 := .close 38 0x63b16370b17061703170b7607360716073a870a8a387b073806373b163b18671b371a371316073a881a781a563b1b371b761a37063703170816073a885a780a7b1a2b0a2a751a251a051a370
private theorem box30597_15_gram81_checked : box30597_15_gram81.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram80_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram81_run (by decide +kernel)

private def box30597_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram80_right.bind (run row30597Orientation.signs 25 0x70a8806363b18671316081a781a5a78563b1316085ba63b1b871b571b371b76163703170816073a880a781a5b1a2a751a251))).map Grid.toRows)
private def box30597_15_gram82_run0 : Option (Grid 12) := box30597_15_gram82_run0Rows.map Grid.ofRows
private theorem box30597_15_gram82_run0_eq : (box30597_15_gram80_right.bind (run row30597Orientation.signs 25 0x70a8806363b18671316081a781a5a78563b1316085ba63b1b871b571b371b76163703170816073a880a781a5b1a2a751a251)) = box30597_15_gram82_run0 := by decide +kernel

private theorem box30597_15_gram82_run : box30597_15_gram80_right.bind (run row30597Orientation.signs 25 0x70a8806363b18671316081a781a5a78563b1316085ba63b1b871b571b371b76163703170816073a880a781a5b1a2a751a251) = box30597_15_gram82_run0 :=
  box30597_15_gram82_run0_eq

def box30597_15_gram82 : Tree 12 := .close 25 0x70a8806363b18671316081a781a5a78563b1316085ba63b1b871b571b371b76163703170816073a880a781a5b1a2a751a251
private theorem box30597_15_gram82_checked : box30597_15_gram82.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram80_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram82_run (by decide +kernel)

def box30597_15_gram80 : Tree 12 := .split 22 0x73a8a37073a863716351a370537073a8a370312073545471a7515370327053107152615270526052a0515021 1 10 (171214829638769) box30597_15_gram81 box30597_15_gram82
private theorem box30597_15_gram80_checked : box30597_15_gram80.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram80_run box30597_15_gram80_left_eq box30597_15_gram80_right_eq box30597_15_gram81_checked box30597_15_gram82_checked

private def box30597_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram79_right.bind (run row30597Orientation.signs 13 0x71a881a5857181a781a5816085a780a7a75171527052a0515021))).map Grid.toRows)
private def box30597_15_gram83_run0 : Option (Grid 12) := box30597_15_gram83_run0Rows.map Grid.ofRows
private theorem box30597_15_gram83_run0_eq : (box30597_15_gram79_right.bind (run row30597Orientation.signs 13 0x71a881a5857181a781a5816085a780a7a75171527052a0515021)) = box30597_15_gram83_run0 := by decide +kernel

private theorem box30597_15_gram83_run : box30597_15_gram79_right.bind (run row30597Orientation.signs 13 0x71a881a5857181a781a5816085a780a7a75171527052a0515021) = box30597_15_gram83_run0 :=
  box30597_15_gram83_run0_eq

def box30597_15_gram83 : Tree 12 := .close 13 0x71a881a5857181a781a5816085a780a7a75171527052a0515021
private theorem box30597_15_gram83_checked : box30597_15_gram83.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram83_run (by decide +kernel)

def box30597_15_gram79 : Tree 12 := .split 0 0x0 1 2 (152592761824857) box30597_15_gram80 box30597_15_gram83
private theorem box30597_15_gram79_checked : box30597_15_gram79.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram79_run box30597_15_gram79_left_eq box30597_15_gram79_right_eq box30597_15_gram80_checked box30597_15_gram83_checked

def box30597_15_gram75 : Tree 12 := .split 1 0x3120 1 10 (163518024036635) box30597_15_gram76 box30597_15_gram79
private theorem box30597_15_gram75_checked : box30597_15_gram75.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram75_run box30597_15_gram75_left_eq box30597_15_gram75_right_eq box30597_15_gram76_checked box30597_15_gram79_checked

def box30597_15_gram59 : Tree 12 := .split 0 0x0 1 2 (139078078831328) box30597_15_gram60 box30597_15_gram75
theorem box30597_15_gram59_checked : box30597_15_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram59_run box30597_15_gram59_left_eq box30597_15_gram59_right_eq box30597_15_gram60_checked box30597_15_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
