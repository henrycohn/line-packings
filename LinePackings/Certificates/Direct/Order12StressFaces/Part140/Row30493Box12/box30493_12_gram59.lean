module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

/-! # Gram checks for row 30493 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram17_right.bind (run row30493Orientation.signs 2 0x21537032))).map Grid.toRows)
private def box30493_12_gram59_run0 : Option (Grid 12) := box30493_12_gram59_run0Rows.map Grid.ofRows
private theorem box30493_12_gram59_run0_eq : (box30493_12_gram17_right.bind (run row30493Orientation.signs 2 0x21537032)) = box30493_12_gram59_run0 := by decide +kernel

private theorem box30493_12_gram59_run : box30493_12_gram17_right.bind (run row30493Orientation.signs 2 0x21537032) = box30493_12_gram59_run0 :=
  box30493_12_gram59_run0_eq

private def box30493_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram59_run0 0 0 3 5 (-106214206428788) false).map Grid.toRows)
private def box30493_12_gram59_left : Option (Grid 12) := box30493_12_gram59_leftRows.map Grid.ofRows
private theorem box30493_12_gram59_left_eq : splitChild? row30493Orientation.signs box30493_12_gram59_run0 0 0 3 5 (-106214206428788) false = box30493_12_gram59_left := by decide +kernel

private def box30493_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram59_run0 0 0 3 5 (-106214206428788) true).map Grid.toRows)
private def box30493_12_gram59_right : Option (Grid 12) := box30493_12_gram59_rightRows.map Grid.ofRows
private theorem box30493_12_gram59_right_eq : splitChild? row30493Orientation.signs box30493_12_gram59_run0 0 0 3 5 (-106214206428788) true = box30493_12_gram59_right := by decide +kernel

private def box30493_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram59_left.bind (run row30493Orientation.signs 17 0x74306410439250614231403143108762615260529132765031208653215363525032))).map Grid.toRows)
private def box30493_12_gram60_run0 : Option (Grid 12) := box30493_12_gram60_run0Rows.map Grid.ofRows
private theorem box30493_12_gram60_run0_eq : (box30493_12_gram59_left.bind (run row30493Orientation.signs 17 0x74306410439250614231403143108762615260529132765031208653215363525032)) = box30493_12_gram60_run0 := by decide +kernel

private theorem box30493_12_gram60_run : box30493_12_gram59_left.bind (run row30493Orientation.signs 17 0x74306410439250614231403143108762615260529132765031208653215363525032) = box30493_12_gram60_run0 :=
  box30493_12_gram60_run0_eq

private def box30493_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram60_run0 0 0 2 3 (92891956654297) false).map Grid.toRows)
private def box30493_12_gram60_left : Option (Grid 12) := box30493_12_gram60_leftRows.map Grid.ofRows
private theorem box30493_12_gram60_left_eq : splitChild? row30493Orientation.signs box30493_12_gram60_run0 0 0 2 3 (92891956654297) false = box30493_12_gram60_left := by decide +kernel

private def box30493_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram60_run0 0 0 2 3 (92891956654297) true).map Grid.toRows)
private def box30493_12_gram60_right : Option (Grid 12) := box30493_12_gram60_rightRows.map Grid.ofRows
private theorem box30493_12_gram60_right_eq : splitChild? row30493Orientation.signs box30493_12_gram60_run0 0 0 2 3 (92891956654297) true = box30493_12_gram60_right := by decide +kernel

private def box30493_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram60_left.bind (run row30493Orientation.signs 11 0x81734392756276327120703250326351423140313120))).map Grid.toRows)
private def box30493_12_gram61_run0 : Option (Grid 12) := box30493_12_gram61_run0Rows.map Grid.ofRows
private theorem box30493_12_gram61_run0_eq : (box30493_12_gram60_left.bind (run row30493Orientation.signs 11 0x81734392756276327120703250326351423140313120)) = box30493_12_gram61_run0 := by decide +kernel

private theorem box30493_12_gram61_run : box30493_12_gram60_left.bind (run row30493Orientation.signs 11 0x81734392756276327120703250326351423140313120) = box30493_12_gram61_run0 :=
  box30493_12_gram61_run0_eq

private def box30493_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram61_run0 0 0 3 5 (-111901781067669) false).map Grid.toRows)
private def box30493_12_gram61_left : Option (Grid 12) := box30493_12_gram61_leftRows.map Grid.ofRows
private theorem box30493_12_gram61_left_eq : splitChild? row30493Orientation.signs box30493_12_gram61_run0 0 0 3 5 (-111901781067669) false = box30493_12_gram61_left := by decide +kernel

private def box30493_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram61_run0 0 0 3 5 (-111901781067669) true).map Grid.toRows)
private def box30493_12_gram61_right : Option (Grid 12) := box30493_12_gram61_rightRows.map Grid.ofRows
private theorem box30493_12_gram61_right_eq : splitChild? row30493Orientation.signs box30493_12_gram61_run0 0 0 3 5 (-111901781067669) true = box30493_12_gram61_right := by decide +kernel

private def box30493_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram61_left.bind (run row30493Orientation.signs 32 0x81bab8a4a184b160845084bab4a84085b475b07580738753506174315480b860b5608450745084ba5497b475b0758153749243926072756261527632423140315021b860b560745031205497b0759783807398538753865371532153635260529532503263517531))).map Grid.toRows)
private def box30493_12_gram62_run0 : Option (Grid 12) := box30493_12_gram62_run0Rows.map Grid.ofRows
private theorem box30493_12_gram62_run0_eq : (box30493_12_gram61_left.bind (run row30493Orientation.signs 32 0x81bab8a4a184b160845084bab4a84085b475b07580738753506174315480b860b5608450745084ba5497b475b0758153749243926072756261527632423140315021b860b560745031205497b0759783807398538753865371532153635260529532503263517531)) = box30493_12_gram62_run0 := by decide +kernel

private def box30493_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram62_run0.bind (run row30493Orientation.signs 20 0x81bab8a4a184b160845084bab4a84085b475b07580738753506174315480b860b5608450745084ba))).map Grid.toRows)
private def box30493_12_gram62_run32 : Option (Grid 12) := box30493_12_gram62_run32Rows.map Grid.ofRows
private theorem box30493_12_gram62_run32_eq : (box30493_12_gram62_run0.bind (run row30493Orientation.signs 20 0x81bab8a4a184b160845084bab4a84085b475b07580738753506174315480b860b5608450745084ba)) = box30493_12_gram62_run32 := by decide +kernel

private theorem box30493_12_gram62_run : box30493_12_gram61_left.bind (run row30493Orientation.signs 52 0x81bab8a4a184b160845084bab4a84085b475b07580738753506174315480b860b5608450745084ba5497b475b0758153749243926072756261527632423140315021b860b560745031205497b0759783807398538753865371532153635260529532503263517531) = box30493_12_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x81bab8a4a184b160845084bab4a84085b475b07580738753506174315480b860b5608450745084ba5497b475b0758153749243926072756261527632423140315021b860b560745031205497b0759783807398538753865371532153635260529532503263517531 box30493_12_gram62_run0_eq (box30493_12_gram62_run32_eq)

def box30493_12_gram62 : Tree 12 := .close 52 0x81bab8a4a184b160845084bab4a84085b475b07580738753506174315480b860b5608450745084ba5497b475b0758153749243926072756261527632423140315021b860b560745031205497b0759783807398538753865371532153635260529532503263517531
private theorem box30493_12_gram62_checked : box30493_12_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram62_run (by decide +kernel)

private def box30493_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram61_right.bind (run row30493Orientation.signs 25 0xa184b56084bab475b075b860b5607450b0755471b56086507450b07580738753607275627632547154977453815363529531))).map Grid.toRows)
private def box30493_12_gram63_run0 : Option (Grid 12) := box30493_12_gram63_run0Rows.map Grid.ofRows
private theorem box30493_12_gram63_run0_eq : (box30493_12_gram61_right.bind (run row30493Orientation.signs 25 0xa184b56084bab475b075b860b5607450b0755471b56086507450b07580738753607275627632547154977453815363529531)) = box30493_12_gram63_run0 := by decide +kernel

private theorem box30493_12_gram63_run : box30493_12_gram61_right.bind (run row30493Orientation.signs 25 0xa184b56084bab475b075b860b5607450b0755471b56086507450b07580738753607275627632547154977453815363529531) = box30493_12_gram63_run0 :=
  box30493_12_gram63_run0_eq

private def box30493_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram63_run0 0 0 2 3 (88155971285023) false).map Grid.toRows)
private def box30493_12_gram63_left : Option (Grid 12) := box30493_12_gram63_leftRows.map Grid.ofRows
private theorem box30493_12_gram63_left_eq : splitChild? row30493Orientation.signs box30493_12_gram63_run0 0 0 2 3 (88155971285023) false = box30493_12_gram63_left := by decide +kernel

private def box30493_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram63_run0 0 0 2 3 (88155971285023) true).map Grid.toRows)
private def box30493_12_gram63_right : Option (Grid 12) := box30493_12_gram63_rightRows.map Grid.ofRows
private theorem box30493_12_gram63_right_eq : splitChild? row30493Orientation.signs box30493_12_gram63_run0 0 0 2 3 (88155971285023) true = box30493_12_gram63_right := by decide +kernel

private def box30493_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram63_left.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560b0a8a086a061a6b0a0b8a086b075a041a6b0b8a0a680b860b5608650b075a18460727632a0414031b56084bab475b075817380738753607263527632753270325032))).map Grid.toRows)
private def box30493_12_gram64_run0 : Option (Grid 12) := box30493_12_gram64_run0Rows.map Grid.ofRows
private theorem box30493_12_gram64_run0_eq : (box30493_12_gram63_left.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560b0a8a086a061a6b0a0b8a086b075a041a6b0b8a0a680b860b5608650b075a18460727632a0414031b56084bab475b075817380738753607263527632753270325032)) = box30493_12_gram64_run0 := by decide +kernel

private def box30493_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram64_run0.bind (run row30493Orientation.signs 7 0x80bab075a061a6b0b860b560b0a8))).map Grid.toRows)
private def box30493_12_gram64_run32 : Option (Grid 12) := box30493_12_gram64_run32Rows.map Grid.ofRows
private theorem box30493_12_gram64_run32_eq : (box30493_12_gram64_run0.bind (run row30493Orientation.signs 7 0x80bab075a061a6b0b860b560b0a8)) = box30493_12_gram64_run32 := by decide +kernel

private theorem box30493_12_gram64_run : box30493_12_gram63_left.bind (run row30493Orientation.signs 39 0x80bab075a061a6b0b860b560b0a8a086a061a6b0a0b8a086b075a041a6b0b8a0a680b860b5608650b075a18460727632a0414031b56084bab475b075817380738753607263527632753270325032) = box30493_12_gram64_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x80bab075a061a6b0b860b560b0a8a086a061a6b0a0b8a086b075a041a6b0b8a0a680b860b5608650b075a18460727632a0414031b56084bab475b075817380738753607263527632753270325032 box30493_12_gram64_run0_eq (box30493_12_gram64_run32_eq)

def box30493_12_gram64 : Tree 12 := .close 39 0x80bab075a061a6b0b860b560b0a8a086a061a6b0a0b8a086b075a041a6b0b8a0a680b860b5608650b075a18460727632a0414031b56084bab475b075817380738753607263527632753270325032
private theorem box30493_12_gram64_checked : box30493_12_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram64_run (by decide +kernel)

private def box30493_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram63_right.bind (run row30493Orientation.signs 28 0x821081baa1b8b1a881738753756276326351b8a0b860b160865071203120b0758073875321536072756263527632703250326351a0413120))).map Grid.toRows)
private def box30493_12_gram65_run0 : Option (Grid 12) := box30493_12_gram65_run0Rows.map Grid.ofRows
private theorem box30493_12_gram65_run0_eq : (box30493_12_gram63_right.bind (run row30493Orientation.signs 28 0x821081baa1b8b1a881738753756276326351b8a0b860b160865071203120b0758073875321536072756263527632703250326351a0413120)) = box30493_12_gram65_run0 := by decide +kernel

private theorem box30493_12_gram65_run : box30493_12_gram63_right.bind (run row30493Orientation.signs 28 0x821081baa1b8b1a881738753756276326351b8a0b860b160865071203120b0758073875321536072756263527632703250326351a0413120) = box30493_12_gram65_run0 :=
  box30493_12_gram65_run0_eq

def box30493_12_gram65 : Tree 12 := .close 28 0x821081baa1b8b1a881738753756276326351b8a0b860b160865071203120b0758073875321536072756263527632703250326351a0413120
private theorem box30493_12_gram65_checked : box30493_12_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram65_run (by decide +kernel)

def box30493_12_gram63 : Tree 12 := .split 25 0xa184b56084bab475b075b860b5607450b0755471b56086507450b07580738753607275627632547154977453815363529531 2 3 (88155971285023) box30493_12_gram64 box30493_12_gram65
private theorem box30493_12_gram63_checked : box30493_12_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram63_run box30493_12_gram63_left_eq box30493_12_gram63_right_eq box30493_12_gram64_checked box30493_12_gram65_checked

def box30493_12_gram61 : Tree 12 := .split 11 0x81734392756276327120703250326351423140313120 3 5 (-111901781067669) box30493_12_gram62 box30493_12_gram63
private theorem box30493_12_gram61_checked : box30493_12_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram61_run box30493_12_gram61_left_eq box30493_12_gram61_right_eq box30493_12_gram62_checked box30493_12_gram63_checked

private def box30493_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram60_right.bind (run row30493Orientation.signs 32 0xb5a4a5845480b450845084ba5497b596b975b475b0754075957497838073986395638753865374927562635276327032635132519231423153215021b860b560745031205496b07580638653215375626352605276329532703250326351))).map Grid.toRows)
private def box30493_12_gram66_run0 : Option (Grid 12) := box30493_12_gram66_run0Rows.map Grid.ofRows
private theorem box30493_12_gram66_run0_eq : (box30493_12_gram60_right.bind (run row30493Orientation.signs 32 0xb5a4a5845480b450845084ba5497b596b975b475b0754075957497838073986395638753865374927562635276327032635132519231423153215021b860b560745031205496b07580638653215375626352605276329532703250326351)) = box30493_12_gram66_run0 := by decide +kernel

private def box30493_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram66_run0.bind (run row30493Orientation.signs 15 0xb5a4a5845480b450845084ba5497b596b975b475b0754075957497838073))).map Grid.toRows)
private def box30493_12_gram66_run32 : Option (Grid 12) := box30493_12_gram66_run32Rows.map Grid.ofRows
private theorem box30493_12_gram66_run32_eq : (box30493_12_gram66_run0.bind (run row30493Orientation.signs 15 0xb5a4a5845480b450845084ba5497b596b975b475b0754075957497838073)) = box30493_12_gram66_run32 := by decide +kernel

private theorem box30493_12_gram66_run : box30493_12_gram60_right.bind (run row30493Orientation.signs 47 0xb5a4a5845480b450845084ba5497b596b975b475b0754075957497838073986395638753865374927562635276327032635132519231423153215021b860b560745031205496b07580638653215375626352605276329532703250326351) = box30493_12_gram66_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0xb5a4a5845480b450845084ba5497b596b975b475b0754075957497838073986395638753865374927562635276327032635132519231423153215021b860b560745031205496b07580638653215375626352605276329532703250326351 box30493_12_gram66_run0_eq (box30493_12_gram66_run32_eq)

def box30493_12_gram66 : Tree 12 := .close 47 0xb5a4a5845480b450845084ba5497b596b975b475b0754075957497838073986395638753865374927562635276327032635132519231423153215021b860b560745031205496b07580638653215375626352605276329532703250326351
private theorem box30493_12_gram66_checked : box30493_12_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram66_run (by decide +kernel)

def box30493_12_gram60 : Tree 12 := .split 17 0x74306410439250614231403143108762615260529132765031208653215363525032 2 3 (92891956654297) box30493_12_gram61 box30493_12_gram66
private theorem box30493_12_gram60_checked : box30493_12_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram60_run box30493_12_gram60_left_eq box30493_12_gram60_right_eq box30493_12_gram61_checked box30493_12_gram66_checked

private theorem box30493_12_gram67_run : box30493_12_gram59_right.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram59_right :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram59_right

private def box30493_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram59_right 0 0 2 3 (92891956654297) false).map Grid.toRows)
private def box30493_12_gram67_left : Option (Grid 12) := box30493_12_gram67_leftRows.map Grid.ofRows
private theorem box30493_12_gram67_left_eq : splitChild? row30493Orientation.signs box30493_12_gram59_right 0 0 2 3 (92891956654297) false = box30493_12_gram67_left := by decide +kernel

private def box30493_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram59_right 0 0 2 3 (92891956654297) true).map Grid.toRows)
private def box30493_12_gram67_right : Option (Grid 12) := box30493_12_gram67_rightRows.map Grid.ofRows
private theorem box30493_12_gram67_right_eq : splitChild? row30493Orientation.signs box30493_12_gram59_right 0 0 2 3 (92891956654297) true = box30493_12_gram67_right := by decide +kernel

private def box30493_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram67_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
private def box30493_12_gram68_run0 : Option (Grid 12) := box30493_12_gram68_run0Rows.map Grid.ofRows
private theorem box30493_12_gram68_run0_eq : (box30493_12_gram67_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_12_gram68_run0 := by decide +kernel

private theorem box30493_12_gram68_run : box30493_12_gram67_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_12_gram68_run0 :=
  box30493_12_gram68_run0_eq

private def box30493_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram68_run0 0 0 3 5 (-100526631789908) false).map Grid.toRows)
private def box30493_12_gram68_left : Option (Grid 12) := box30493_12_gram68_leftRows.map Grid.ofRows
private theorem box30493_12_gram68_left_eq : splitChild? row30493Orientation.signs box30493_12_gram68_run0 0 0 3 5 (-100526631789908) false = box30493_12_gram68_left := by decide +kernel

private def box30493_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram68_run0 0 0 3 5 (-100526631789908) true).map Grid.toRows)
private def box30493_12_gram68_right : Option (Grid 12) := box30493_12_gram68_rightRows.map Grid.ofRows
private theorem box30493_12_gram68_right_eq : splitChild? row30493Orientation.signs box30493_12_gram68_run0 0 0 3 5 (-100526631789908) true = box30493_12_gram68_right := by decide +kernel

private def box30493_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram68_left.bind (run row30493Orientation.signs 5 0x75627632765021535032))).map Grid.toRows)
private def box30493_12_gram69_run0 : Option (Grid 12) := box30493_12_gram69_run0Rows.map Grid.ofRows
private theorem box30493_12_gram69_run0_eq : (box30493_12_gram68_left.bind (run row30493Orientation.signs 5 0x75627632765021535032)) = box30493_12_gram69_run0 := by decide +kernel

private theorem box30493_12_gram69_run : box30493_12_gram68_left.bind (run row30493Orientation.signs 5 0x75627632765021535032) = box30493_12_gram69_run0 :=
  box30493_12_gram69_run0_eq

private def box30493_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram69_run0 0 0 2 3 (88155971285023) false).map Grid.toRows)
private def box30493_12_gram69_left : Option (Grid 12) := box30493_12_gram69_leftRows.map Grid.ofRows
private theorem box30493_12_gram69_left_eq : splitChild? row30493Orientation.signs box30493_12_gram69_run0 0 0 2 3 (88155971285023) false = box30493_12_gram69_left := by decide +kernel

private def box30493_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram69_run0 0 0 2 3 (88155971285023) true).map Grid.toRows)
private def box30493_12_gram69_right : Option (Grid 12) := box30493_12_gram69_rightRows.map Grid.ofRows
private theorem box30493_12_gram69_right_eq : splitChild? row30493Orientation.signs box30493_12_gram69_run0 0 0 2 3 (88155971285023) true = box30493_12_gram69_right := by decide +kernel

private def box30493_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram69_left.bind (run row30493Orientation.signs 32 0x821081bab860b160a1608160a0b8b0a8a061a6b0b8a0a0b8b075a041b860b560a1b3a083b160a3b8b375b0754031b860b560b07580738753865382538153615343926352605275327032503242313120))).map Grid.toRows)
private def box30493_12_gram70_run0 : Option (Grid 12) := box30493_12_gram70_run0Rows.map Grid.ofRows
private theorem box30493_12_gram70_run0_eq : (box30493_12_gram69_left.bind (run row30493Orientation.signs 32 0x821081bab860b160a1608160a0b8b0a8a061a6b0b8a0a0b8b075a041b860b560a1b3a083b160a3b8b375b0754031b860b560b07580738753865382538153615343926352605275327032503242313120)) = box30493_12_gram70_run0 := by decide +kernel

private def box30493_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram70_run0.bind (run row30493Orientation.signs 8 0x821081bab860b160a1608160a0b8b0a8))).map Grid.toRows)
private def box30493_12_gram70_run32 : Option (Grid 12) := box30493_12_gram70_run32Rows.map Grid.ofRows
private theorem box30493_12_gram70_run32_eq : (box30493_12_gram70_run0.bind (run row30493Orientation.signs 8 0x821081bab860b160a1608160a0b8b0a8)) = box30493_12_gram70_run32 := by decide +kernel

private theorem box30493_12_gram70_run : box30493_12_gram69_left.bind (run row30493Orientation.signs 40 0x821081bab860b160a1608160a0b8b0a8a061a6b0b8a0a0b8b075a041b860b560a1b3a083b160a3b8b375b0754031b860b560b07580738753865382538153615343926352605275327032503242313120) = box30493_12_gram70_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x821081bab860b160a1608160a0b8b0a8a061a6b0b8a0a0b8b075a041b860b560a1b3a083b160a3b8b375b0754031b860b560b07580738753865382538153615343926352605275327032503242313120 box30493_12_gram70_run0_eq (box30493_12_gram70_run32_eq)

def box30493_12_gram70 : Tree 12 := .close 40 0x821081bab860b160a1608160a0b8b0a8a061a6b0b8a0a0b8b075a041b860b560a1b3a083b160a3b8b375b0754031b860b560b07580738753865382538153615343926352605275327032503242313120
private theorem box30493_12_gram70_checked : box30493_12_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram70_run (by decide +kernel)

private def box30493_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram69_right.bind (run row30493Orientation.signs 32 0x81baa1b8b1a8b8a0b860b160b0a8b075a041b860b560b075a1b3b153a3b8b3758153607276324031b860b560b16081608650b07580738753615343926352605275327032503242313120))).map Grid.toRows)
private def box30493_12_gram71_run0 : Option (Grid 12) := box30493_12_gram71_run0Rows.map Grid.ofRows
private theorem box30493_12_gram71_run0_eq : (box30493_12_gram69_right.bind (run row30493Orientation.signs 32 0x81baa1b8b1a8b8a0b860b160b0a8b075a041b860b560b075a1b3b153a3b8b3758153607276324031b860b560b16081608650b07580738753615343926352605275327032503242313120)) = box30493_12_gram71_run0 := by decide +kernel

private def box30493_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram71_run0.bind (run row30493Orientation.signs 5 0x81baa1b8b1a8b8a0b860))).map Grid.toRows)
private def box30493_12_gram71_run32 : Option (Grid 12) := box30493_12_gram71_run32Rows.map Grid.ofRows
private theorem box30493_12_gram71_run32_eq : (box30493_12_gram71_run0.bind (run row30493Orientation.signs 5 0x81baa1b8b1a8b8a0b860)) = box30493_12_gram71_run32 := by decide +kernel

private theorem box30493_12_gram71_run : box30493_12_gram69_right.bind (run row30493Orientation.signs 37 0x81baa1b8b1a8b8a0b860b160b0a8b075a041b860b560b075a1b3b153a3b8b3758153607276324031b860b560b16081608650b07580738753615343926352605275327032503242313120) = box30493_12_gram71_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x81baa1b8b1a8b8a0b860b160b0a8b075a041b860b560b075a1b3b153a3b8b3758153607276324031b860b560b16081608650b07580738753615343926352605275327032503242313120 box30493_12_gram71_run0_eq (box30493_12_gram71_run32_eq)

def box30493_12_gram71 : Tree 12 := .close 37 0x81baa1b8b1a8b8a0b860b160b0a8b075a041b860b560b075a1b3b153a3b8b3758153607276324031b860b560b16081608650b07580738753615343926352605275327032503242313120
private theorem box30493_12_gram71_checked : box30493_12_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram71_run (by decide +kernel)

def box30493_12_gram69 : Tree 12 := .split 5 0x75627632765021535032 2 3 (88155971285023) box30493_12_gram70 box30493_12_gram71
private theorem box30493_12_gram69_checked : box30493_12_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram69_run box30493_12_gram69_left_eq box30493_12_gram69_right_eq box30493_12_gram70_checked box30493_12_gram71_checked

private theorem box30493_12_gram72_run : box30493_12_gram68_right.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram68_right :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram68_right

private def box30493_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram68_right 0 0 2 3 (88155971285023) false).map Grid.toRows)
private def box30493_12_gram72_left : Option (Grid 12) := box30493_12_gram72_leftRows.map Grid.ofRows
private theorem box30493_12_gram72_left_eq : splitChild? row30493Orientation.signs box30493_12_gram68_right 0 0 2 3 (88155971285023) false = box30493_12_gram72_left := by decide +kernel

private def box30493_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram68_right 0 0 2 3 (88155971285023) true).map Grid.toRows)
private def box30493_12_gram72_right : Option (Grid 12) := box30493_12_gram72_rightRows.map Grid.ofRows
private theorem box30493_12_gram72_right_eq : splitChild? row30493Orientation.signs box30493_12_gram68_right 0 0 2 3 (88155971285023) true = box30493_12_gram72_right := by decide +kernel

private def box30493_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram72_left.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0b8a0a280b860b560b160a160a3b8a0b8b0a8a286a061a6b0b8a0a0b8a061a6b0b8a0b075a0414031b860b560a0b8b075a1b3a083817343924231b860b560b16071203120a3b89286b375b175b0759853439298324231b860b560615021507120b075926580739563875386538253439263526052953275327032503242313120))).map Grid.toRows)
private def box30493_12_gram73_run0 : Option (Grid 12) := box30493_12_gram73_run0Rows.map Grid.ofRows
private theorem box30493_12_gram73_run0_eq : (box30493_12_gram72_left.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0b8a0a280b860b560b160a160a3b8a0b8b0a8a286a061a6b0b8a0a0b8a061a6b0b8a0b075a0414031b860b560a0b8b075a1b3a083817343924231b860b560b16071203120a3b89286b375b175b0759853439298324231b860b560615021507120b075926580739563875386538253439263526052953275327032503242313120)) = box30493_12_gram73_run0 := by decide +kernel

private def box30493_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram73_run0.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0b8a0a280b860b560b160a160a3b8a0b8b0a8a286a061a6b0b8a0a0b8a061a6b0b8a0b075a0414031b860b560a0b8b075a1b3a083817343924231b860b560b160))).map Grid.toRows)
private def box30493_12_gram73_run32 : Option (Grid 12) := box30493_12_gram73_run32Rows.map Grid.ofRows
private theorem box30493_12_gram73_run32_eq : (box30493_12_gram73_run0.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0b8a0a280b860b560b160a160a3b8a0b8b0a8a286a061a6b0b8a0a0b8a061a6b0b8a0b075a0414031b860b560a0b8b075a1b3a083817343924231b860b560b160)) = box30493_12_gram73_run32 := by decide +kernel

private def box30493_12_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram73_run32.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0))).map Grid.toRows)
private def box30493_12_gram73_run64 : Option (Grid 12) := box30493_12_gram73_run64Rows.map Grid.ofRows
private theorem box30493_12_gram73_run64_eq : (box30493_12_gram73_run32.bind (run row30493Orientation.signs 32 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0)) = box30493_12_gram73_run64 := by decide +kernel

private def box30493_12_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram73_run64.bind (run row30493Orientation.signs 11 0x319663856185318591a4a982a961a6b086b0b8a0a680))).map Grid.toRows)
private def box30493_12_gram73_run96 : Option (Grid 12) := box30493_12_gram73_run96Rows.map Grid.ofRows
private theorem box30493_12_gram73_run96_eq : (box30493_12_gram73_run64.bind (run row30493Orientation.signs 11 0x319663856185318591a4a982a961a6b086b0b8a0a680)) = box30493_12_gram73_run96 := by decide +kernel

private theorem box30493_12_gram73_run : box30493_12_gram72_left.bind (run row30493Orientation.signs 107 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0b8a0a280b860b560b160a160a3b8a0b8b0a8a286a061a6b0b8a0a0b8a061a6b0b8a0b075a0414031b860b560a0b8b075a1b3a083817343924231b860b560b16071203120a3b89286b375b175b0759853439298324231b860b560615021507120b075926580739563875386538253439263526052953275327032503242313120) = box30493_12_gram73_run96 :=
  run_from_eq row30493Orientation.signs 32 75 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0b8a0a280b860b560b160a160a3b8a0b8b0a8a286a061a6b0b8a0a0b8a061a6b0b8a0b075a0414031b860b560a0b8b075a1b3a083817343924231b860b560b16071203120a3b89286b375b175b0759853439298324231b860b560615021507120b075926580739563875386538253439263526052953275327032503242313120 box30493_12_gram73_run0_eq (run_from_eq row30493Orientation.signs 32 43 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0b8a0a280b860b560b160a160a3b8a0b8b0a8a286a061a6b0b8a0a0b8a061a6b0b8a0b075a0414031b860b560a0b8b075a1b3a083817343924231b860b560b160 box30493_12_gram73_run32_eq (run_from_eq row30493Orientation.signs 32 11 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0 box30493_12_gram73_run64_eq (box30493_12_gram73_run96_eq)))

def box30493_12_gram73 : Tree 12 := .close 107 0x319663856185318591a4a982a961a6b086b0b8a0a680a2806180a160816081baa0b8b0a8a286928691856185b175b07591a4a982a061a6b086b0b8a0a280b860b560a16081baa0b8b0a8a286b075b1a3a382a061a6b0b8a0a280b860b560b160a160a3b8a0b8b0a8a286a061a6b0b8a0a0b8a061a6b0b8a0b075a0414031b860b560a0b8b075a1b3a083817343924231b860b560b16071203120a3b89286b375b175b0759853439298324231b860b560615021507120b075926580739563875386538253439263526052953275327032503242313120
private theorem box30493_12_gram73_checked : box30493_12_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram73_run (by decide +kernel)

private def box30493_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram72_right.bind (run row30493Orientation.signs 32 0x65216180218081baa1b8b1a8a185a5b3b8a0b860b560b160a3b8b0a8b375b075a0414031b560a185b075a5b343924231b860b5608160a3b89286b375b07581739853615343924231b860b56071203120b07580739563875386538253215343926352605275327032503242313120))).map Grid.toRows)
private def box30493_12_gram74_run0 : Option (Grid 12) := box30493_12_gram74_run0Rows.map Grid.ofRows
private theorem box30493_12_gram74_run0_eq : (box30493_12_gram72_right.bind (run row30493Orientation.signs 32 0x65216180218081baa1b8b1a8a185a5b3b8a0b860b560b160a3b8b0a8b375b075a0414031b560a185b075a5b343924231b860b5608160a3b89286b375b07581739853615343924231b860b56071203120b07580739563875386538253215343926352605275327032503242313120)) = box30493_12_gram74_run0 := by decide +kernel

private def box30493_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram74_run0.bind (run row30493Orientation.signs 23 0x65216180218081baa1b8b1a8a185a5b3b8a0b860b560b160a3b8b0a8b375b075a0414031b560a185b075a5b34392))).map Grid.toRows)
private def box30493_12_gram74_run32 : Option (Grid 12) := box30493_12_gram74_run32Rows.map Grid.ofRows
private theorem box30493_12_gram74_run32_eq : (box30493_12_gram74_run0.bind (run row30493Orientation.signs 23 0x65216180218081baa1b8b1a8a185a5b3b8a0b860b560b160a3b8b0a8b375b075a0414031b560a185b075a5b34392)) = box30493_12_gram74_run32 := by decide +kernel

private theorem box30493_12_gram74_run : box30493_12_gram72_right.bind (run row30493Orientation.signs 55 0x65216180218081baa1b8b1a8a185a5b3b8a0b860b560b160a3b8b0a8b375b075a0414031b560a185b075a5b343924231b860b5608160a3b89286b375b07581739853615343924231b860b56071203120b07580739563875386538253215343926352605275327032503242313120) = box30493_12_gram74_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0x65216180218081baa1b8b1a8a185a5b3b8a0b860b560b160a3b8b0a8b375b075a0414031b560a185b075a5b343924231b860b5608160a3b89286b375b07581739853615343924231b860b56071203120b07580739563875386538253215343926352605275327032503242313120 box30493_12_gram74_run0_eq (box30493_12_gram74_run32_eq)

def box30493_12_gram74 : Tree 12 := .close 55 0x65216180218081baa1b8b1a8a185a5b3b8a0b860b560b160a3b8b0a8b375b075a0414031b560a185b075a5b343924231b860b5608160a3b89286b375b07581739853615343924231b860b56071203120b07580739563875386538253215343926352605275327032503242313120
private theorem box30493_12_gram74_checked : box30493_12_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram74_run (by decide +kernel)

def box30493_12_gram72 : Tree 12 := .split 0 0x0 2 3 (88155971285023) box30493_12_gram73 box30493_12_gram74
private theorem box30493_12_gram72_checked : box30493_12_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram72_run box30493_12_gram72_left_eq box30493_12_gram72_right_eq box30493_12_gram73_checked box30493_12_gram74_checked

def box30493_12_gram68 : Tree 12 := .split 2 0x87207032 3 5 (-100526631789908) box30493_12_gram69 box30493_12_gram72
private theorem box30493_12_gram68_checked : box30493_12_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram68_run box30493_12_gram68_left_eq box30493_12_gram68_right_eq box30493_12_gram69_checked box30493_12_gram72_checked

private def box30493_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram67_right.bind (run row30493Orientation.signs 32 0x74505497439242314031745054974392745074305471506142314031743043105493978387537453615343926072876275627632765071203120865342532153439263529832953270325032423140313120))).map Grid.toRows)
private def box30493_12_gram75_run0 : Option (Grid 12) := box30493_12_gram75_run0Rows.map Grid.ofRows
private theorem box30493_12_gram75_run0_eq : (box30493_12_gram67_right.bind (run row30493Orientation.signs 32 0x74505497439242314031745054974392745074305471506142314031743043105493978387537453615343926072876275627632765071203120865342532153439263529832953270325032423140313120)) = box30493_12_gram75_run0 := by decide +kernel

private def box30493_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram75_run0.bind (run row30493Orientation.signs 9 0x745054974392423140317450549743927450))).map Grid.toRows)
private def box30493_12_gram75_run32 : Option (Grid 12) := box30493_12_gram75_run32Rows.map Grid.ofRows
private theorem box30493_12_gram75_run32_eq : (box30493_12_gram75_run0.bind (run row30493Orientation.signs 9 0x745054974392423140317450549743927450)) = box30493_12_gram75_run32 := by decide +kernel

private theorem box30493_12_gram75_run : box30493_12_gram67_right.bind (run row30493Orientation.signs 41 0x74505497439242314031745054974392745074305471506142314031743043105493978387537453615343926072876275627632765071203120865342532153439263529832953270325032423140313120) = box30493_12_gram75_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x74505497439242314031745054974392745074305471506142314031743043105493978387537453615343926072876275627632765071203120865342532153439263529832953270325032423140313120 box30493_12_gram75_run0_eq (box30493_12_gram75_run32_eq)

private def box30493_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram75_run32 0 0 3 5 (-100526631789908) false).map Grid.toRows)
private def box30493_12_gram75_left : Option (Grid 12) := box30493_12_gram75_leftRows.map Grid.ofRows
private theorem box30493_12_gram75_left_eq : splitChild? row30493Orientation.signs box30493_12_gram75_run32 0 0 3 5 (-100526631789908) false = box30493_12_gram75_left := by decide +kernel

private def box30493_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram75_run32 0 0 3 5 (-100526631789908) true).map Grid.toRows)
private def box30493_12_gram75_right : Option (Grid 12) := box30493_12_gram75_rightRows.map Grid.ofRows
private theorem box30493_12_gram75_right_eq : splitChild? row30493Orientation.signs box30493_12_gram75_run32 0 0 3 5 (-100526631789908) true = box30493_12_gram75_right := by decide +kernel

private def box30493_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram75_left.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560a0b8b0a8b075a041b860b56086504085b075a1845061b56084ba5497b475b075978380738753745381534392607275626152763250614231b860b5608160745031205497b075978380738753865361532153635295325032))).map Grid.toRows)
private def box30493_12_gram76_run0 : Option (Grid 12) := box30493_12_gram76_run0Rows.map Grid.ofRows
private theorem box30493_12_gram76_run0_eq : (box30493_12_gram75_left.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560a0b8b0a8b075a041b860b56086504085b075a1845061b56084ba5497b475b075978380738753745381534392607275626152763250614231b860b5608160745031205497b075978380738753865361532153635295325032)) = box30493_12_gram76_run0 := by decide +kernel

private def box30493_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram76_run0.bind (run row30493Orientation.signs 18 0x80bab075a061a6b0b860b560a0b8b0a8b075a041b860b56086504085b075a1845061b560))).map Grid.toRows)
private def box30493_12_gram76_run32 : Option (Grid 12) := box30493_12_gram76_run32Rows.map Grid.ofRows
private theorem box30493_12_gram76_run32_eq : (box30493_12_gram76_run0.bind (run row30493Orientation.signs 18 0x80bab075a061a6b0b860b560a0b8b0a8b075a041b860b56086504085b075a1845061b560)) = box30493_12_gram76_run32 := by decide +kernel

private theorem box30493_12_gram76_run : box30493_12_gram75_left.bind (run row30493Orientation.signs 50 0x80bab075a061a6b0b860b560a0b8b0a8b075a041b860b56086504085b075a1845061b56084ba5497b475b075978380738753745381534392607275626152763250614231b860b5608160745031205497b075978380738753865361532153635295325032) = box30493_12_gram76_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x80bab075a061a6b0b860b560a0b8b0a8b075a041b860b56086504085b075a1845061b56084ba5497b475b075978380738753745381534392607275626152763250614231b860b5608160745031205497b075978380738753865361532153635295325032 box30493_12_gram76_run0_eq (box30493_12_gram76_run32_eq)

def box30493_12_gram76 : Tree 12 := .close 50 0x80bab075a061a6b0b860b560a0b8b0a8b075a041b860b56086504085b075a1845061b56084ba5497b475b075978380738753745381534392607275626152763250614231b860b5608160745031205497b075978380738753865361532153635295325032
private theorem box30493_12_gram76_checked : box30493_12_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram76_run (by decide +kernel)

private def box30493_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram75_right.bind (run row30493Orientation.signs 19 0xa18484bab475b86074505497b075978381738073875360727562763250618653745361536352))).map Grid.toRows)
private def box30493_12_gram77_run0 : Option (Grid 12) := box30493_12_gram77_run0Rows.map Grid.ofRows
private theorem box30493_12_gram77_run0_eq : (box30493_12_gram75_right.bind (run row30493Orientation.signs 19 0xa18484bab475b86074505497b075978381738073875360727562763250618653745361536352)) = box30493_12_gram77_run0 := by decide +kernel

private theorem box30493_12_gram77_run : box30493_12_gram75_right.bind (run row30493Orientation.signs 19 0xa18484bab475b86074505497b075978381738073875360727562763250618653745361536352) = box30493_12_gram77_run0 :=
  box30493_12_gram77_run0_eq

private def box30493_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram77_run0 0 0 2 3 (97627942023571) false).map Grid.toRows)
private def box30493_12_gram77_left : Option (Grid 12) := box30493_12_gram77_leftRows.map Grid.ofRows
private theorem box30493_12_gram77_left_eq : splitChild? row30493Orientation.signs box30493_12_gram77_run0 0 0 2 3 (97627942023571) false = box30493_12_gram77_left := by decide +kernel

private def box30493_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram77_run0 0 0 2 3 (97627942023571) true).map Grid.toRows)
private def box30493_12_gram77_right : Option (Grid 12) := box30493_12_gram77_rightRows.map Grid.ofRows
private theorem box30493_12_gram77_right_eq : splitChild? row30493Orientation.signs box30493_12_gram77_run0 0 0 2 3 (97627942023571) true = box30493_12_gram77_right := by decide +kernel

private def box30493_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram77_left.bind (run row30493Orientation.signs 32 0x81baa186a6b0b8a0b160a0b8a086b075b1a4a063a061a041a6b0b860b56081608650b450b075a1848173a06360727632a341a0414031a6b0a680b56084bab475b075a184a0838073875381534392607263527632753270325032a341a04142313120))).map Grid.toRows)
private def box30493_12_gram78_run0 : Option (Grid 12) := box30493_12_gram78_run0Rows.map Grid.ofRows
private theorem box30493_12_gram78_run0_eq : (box30493_12_gram77_left.bind (run row30493Orientation.signs 32 0x81baa186a6b0b8a0b160a0b8a086b075b1a4a063a061a041a6b0b860b56081608650b450b075a1848173a06360727632a341a0414031a6b0a680b56084bab475b075a184a0838073875381534392607263527632753270325032a341a04142313120)) = box30493_12_gram78_run0 := by decide +kernel

private def box30493_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram78_run0.bind (run row30493Orientation.signs 17 0x81baa186a6b0b8a0b160a0b8a086b075b1a4a063a061a041a6b0b860b56081608650))).map Grid.toRows)
private def box30493_12_gram78_run32 : Option (Grid 12) := box30493_12_gram78_run32Rows.map Grid.ofRows
private theorem box30493_12_gram78_run32_eq : (box30493_12_gram78_run0.bind (run row30493Orientation.signs 17 0x81baa186a6b0b8a0b160a0b8a086b075b1a4a063a061a041a6b0b860b56081608650)) = box30493_12_gram78_run32 := by decide +kernel

private theorem box30493_12_gram78_run : box30493_12_gram77_left.bind (run row30493Orientation.signs 49 0x81baa186a6b0b8a0b160a0b8a086b075b1a4a063a061a041a6b0b860b56081608650b450b075a1848173a06360727632a341a0414031a6b0a680b56084bab475b075a184a0838073875381534392607263527632753270325032a341a04142313120) = box30493_12_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x81baa186a6b0b8a0b160a0b8a086b075b1a4a063a061a041a6b0b860b56081608650b450b075a1848173a06360727632a341a0414031a6b0a680b56084bab475b075a184a0838073875381534392607263527632753270325032a341a04142313120 box30493_12_gram78_run0_eq (box30493_12_gram78_run32_eq)

def box30493_12_gram78 : Tree 12 := .close 49 0x81baa186a6b0b8a0b160a0b8a086b075b1a4a063a061a041a6b0b860b56081608650b450b075a1848173a06360727632a341a0414031a6b0a680b56084bab475b075a184a0838073875381534392607263527632753270325032a341a04142313120
private theorem box30493_12_gram78_checked : box30493_12_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram78_run (by decide +kernel)

private def box30493_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram77_right.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b5608650a0b8a086b0758073a063875361536072756276325061a041a6b0b8a0a680b860b56086503120b075a184a08380738753815361532153607275626352763270325032a341a0413120))).map Grid.toRows)
private def box30493_12_gram79_run0 : Option (Grid 12) := box30493_12_gram79_run0Rows.map Grid.ofRows
private theorem box30493_12_gram79_run0_eq : (box30493_12_gram77_right.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b5608650a0b8a086b0758073a063875361536072756276325061a041a6b0b8a0a680b860b56086503120b075a184a08380738753815361532153607275626352763270325032a341a0413120)) = box30493_12_gram79_run0 := by decide +kernel

private def box30493_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram79_run0.bind (run row30493Orientation.signs 11 0xb0a8b075a061a6b0b860b5608650a0b8a086b0758073))).map Grid.toRows)
private def box30493_12_gram79_run32 : Option (Grid 12) := box30493_12_gram79_run32Rows.map Grid.ofRows
private theorem box30493_12_gram79_run32_eq : (box30493_12_gram79_run0.bind (run row30493Orientation.signs 11 0xb0a8b075a061a6b0b860b5608650a0b8a086b0758073)) = box30493_12_gram79_run32 := by decide +kernel

private theorem box30493_12_gram79_run : box30493_12_gram77_right.bind (run row30493Orientation.signs 43 0xb0a8b075a061a6b0b860b5608650a0b8a086b0758073a063875361536072756276325061a041a6b0b8a0a680b860b56086503120b075a184a08380738753815361532153607275626352763270325032a341a0413120) = box30493_12_gram79_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xb0a8b075a061a6b0b860b5608650a0b8a086b0758073a063875361536072756276325061a041a6b0b8a0a680b860b56086503120b075a184a08380738753815361532153607275626352763270325032a341a0413120 box30493_12_gram79_run0_eq (box30493_12_gram79_run32_eq)

def box30493_12_gram79 : Tree 12 := .close 43 0xb0a8b075a061a6b0b860b5608650a0b8a086b0758073a063875361536072756276325061a041a6b0b8a0a680b860b56086503120b075a184a08380738753815361532153607275626352763270325032a341a0413120
private theorem box30493_12_gram79_checked : box30493_12_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram79_run (by decide +kernel)

def box30493_12_gram77 : Tree 12 := .split 19 0xa18484bab475b86074505497b075978381738073875360727562763250618653745361536352 2 3 (97627942023571) box30493_12_gram78 box30493_12_gram79
private theorem box30493_12_gram77_checked : box30493_12_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram77_run box30493_12_gram77_left_eq box30493_12_gram77_right_eq box30493_12_gram78_checked box30493_12_gram79_checked

def box30493_12_gram75 : Tree 12 := .split 41 0x74505497439242314031745054974392745074305471506142314031743043105493978387537453615343926072876275627632765071203120865342532153439263529832953270325032423140313120 3 5 (-100526631789908) box30493_12_gram76 box30493_12_gram77
private theorem box30493_12_gram75_checked : box30493_12_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram75_run box30493_12_gram75_left_eq box30493_12_gram75_right_eq box30493_12_gram76_checked box30493_12_gram77_checked

def box30493_12_gram67 : Tree 12 := .split 0 0x0 2 3 (92891956654297) box30493_12_gram68 box30493_12_gram75
private theorem box30493_12_gram67_checked : box30493_12_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram67_run box30493_12_gram67_left_eq box30493_12_gram67_right_eq box30493_12_gram68_checked box30493_12_gram75_checked

def box30493_12_gram59 : Tree 12 := .split 2 0x21537032 3 5 (-106214206428788) box30493_12_gram60 box30493_12_gram67
theorem box30493_12_gram59_checked : box30493_12_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram59_run box30493_12_gram59_left_eq box30493_12_gram59_right_eq box30493_12_gram60_checked box30493_12_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
