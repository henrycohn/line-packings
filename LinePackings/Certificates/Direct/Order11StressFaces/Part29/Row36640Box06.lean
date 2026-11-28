module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
private def box36640_6_start : Option (Grid 11) := box36640_6_startRows.map Grid.ofRows
private theorem box36640_6_start_eq : (some (angleStart row36640Pattern row36640Cuts (196796924326324, 197226789392319))) = box36640_6_start := by decide +kernel

private def box36640_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_start.bind (run row36640Orientation.signs 4 0x9387a975879375a9))).map Grid.toRows)
private def box36640_6_gram0_run0 : Option (Grid 11) := box36640_6_gram0_run0Rows.map Grid.ofRows
private theorem box36640_6_gram0_run0_eq : (box36640_6_start.bind (run row36640Orientation.signs 4 0x9387a975879375a9)) = box36640_6_gram0_run0 := by decide +kernel

private theorem box36640_6_gram0_run : box36640_6_start.bind (run row36640Orientation.signs 4 0x9387a975879375a9) = box36640_6_gram0_run0 :=
  box36640_6_gram0_run0_eq

private def box36640_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram0_run0 0 0 4 5 (100667809781159) false).map Grid.toRows)
private def box36640_6_gram0_left : Option (Grid 11) := box36640_6_gram0_leftRows.map Grid.ofRows
private theorem box36640_6_gram0_left_eq : splitChild? row36640Orientation.signs box36640_6_gram0_run0 0 0 4 5 (100667809781159) false = box36640_6_gram0_left := by decide +kernel

private def box36640_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram0_run0 0 0 4 5 (100667809781159) true).map Grid.toRows)
private def box36640_6_gram0_right : Option (Grid 11) := box36640_6_gram0_rightRows.map Grid.ofRows
private theorem box36640_6_gram0_right_eq : splitChild? row36640Orientation.signs box36640_6_gram0_run0 0 0 4 5 (100667809781159) true = box36640_6_gram0_right := by decide +kernel

private theorem box36640_6_gram1_run : box36640_6_gram0_left.bind (run row36640Orientation.signs 0 0x0) = box36640_6_gram0_left :=
  run_from_zero row36640Orientation.signs 0 box36640_6_gram0_left

private def box36640_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram0_left 0 0 5 6 (100667809781159) false).map Grid.toRows)
private def box36640_6_gram1_left : Option (Grid 11) := box36640_6_gram1_leftRows.map Grid.ofRows
private theorem box36640_6_gram1_left_eq : splitChild? row36640Orientation.signs box36640_6_gram0_left 0 0 5 6 (100667809781159) false = box36640_6_gram1_left := by decide +kernel

private def box36640_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram0_left 0 0 5 6 (100667809781159) true).map Grid.toRows)
private def box36640_6_gram1_right : Option (Grid 11) := box36640_6_gram1_rightRows.map Grid.ofRows
private theorem box36640_6_gram1_right_eq : splitChild? row36640Orientation.signs box36640_6_gram0_left 0 0 5 6 (100667809781159) true = box36640_6_gram1_right := by decide +kernel

private def box36640_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_6_gram2_run0 : Option (Grid 11) := box36640_6_gram2_run0Rows.map Grid.ofRows
private theorem box36640_6_gram2_run0_eq : (box36640_6_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_6_gram2_run0 := by decide +kernel

private theorem box36640_6_gram2_run : box36640_6_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_6_gram2_run0 :=
  box36640_6_gram2_run0_eq

private def box36640_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram2_run0 0 0 4 5 (52388319975579) false).map Grid.toRows)
private def box36640_6_gram2_left : Option (Grid 11) := box36640_6_gram2_leftRows.map Grid.ofRows
private theorem box36640_6_gram2_left_eq : splitChild? row36640Orientation.signs box36640_6_gram2_run0 0 0 4 5 (52388319975579) false = box36640_6_gram2_left := by decide +kernel

private def box36640_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram2_run0 0 0 4 5 (52388319975579) true).map Grid.toRows)
private def box36640_6_gram2_right : Option (Grid 11) := box36640_6_gram2_rightRows.map Grid.ofRows
private theorem box36640_6_gram2_right_eq : splitChild? row36640Orientation.signs box36640_6_gram2_run0 0 0 4 5 (52388319975579) true = box36640_6_gram2_right := by decide +kernel

private def box36640_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram2_left.bind (run row36640Orientation.signs 8 0x549190415021312032102194925491545491312021949154a452))).map Grid.toRows)
private def box36640_6_gram3_run0 : Option (Grid 11) := box36640_6_gram3_run0Rows.map Grid.ofRows
private theorem box36640_6_gram3_run0_eq : (box36640_6_gram2_left.bind (run row36640Orientation.signs 8 0x549190415021312032102194925491545491312021949154a452)) = box36640_6_gram3_run0 := by decide +kernel

private def box36640_6_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram3_run0.bind (run row36640Orientation.signs 5 0x54919041502131203210))).map Grid.toRows)
private def box36640_6_gram3_run8 : Option (Grid 11) := box36640_6_gram3_run8Rows.map Grid.ofRows
private theorem box36640_6_gram3_run8_eq : (box36640_6_gram3_run0.bind (run row36640Orientation.signs 5 0x54919041502131203210)) = box36640_6_gram3_run8 := by decide +kernel

private theorem box36640_6_gram3_run : box36640_6_gram2_left.bind (run row36640Orientation.signs 13 0x549190415021312032102194925491545491312021949154a452) = box36640_6_gram3_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x549190415021312032102194925491545491312021949154a452 box36640_6_gram3_run0_eq (box36640_6_gram3_run8_eq)

private def box36640_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram3_run8 0 0 5 6 (52388319975579) false).map Grid.toRows)
private def box36640_6_gram3_left : Option (Grid 11) := box36640_6_gram3_leftRows.map Grid.ofRows
private theorem box36640_6_gram3_left_eq : splitChild? row36640Orientation.signs box36640_6_gram3_run8 0 0 5 6 (52388319975579) false = box36640_6_gram3_left := by decide +kernel

private def box36640_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram3_run8 0 0 5 6 (52388319975579) true).map Grid.toRows)
private def box36640_6_gram3_right : Option (Grid 11) := box36640_6_gram3_rightRows.map Grid.ofRows
private theorem box36640_6_gram3_right_eq : splitChild? row36640Orientation.signs box36640_6_gram3_run8 0 0 5 6 (52388319975579) true = box36640_6_gram3_right := by decide +kernel

private def box36640_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram3_left.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073a0928092a452984290a170a182a971a9a265a96465a2a062a452a26560529651))).map Grid.toRows)
private def box36640_6_gram4_run0 : Option (Grid 11) := box36640_6_gram4_run0Rows.map Grid.ofRows
private theorem box36640_6_gram4_run0_eq : (box36640_6_gram3_left.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073a0928092a452984290a170a182a971a9a265a96465a2a062a452a26560529651)) = box36640_6_gram4_run0 := by decide +kernel

private def box36640_6_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram4_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073a0928092a452984290a170a182a971a9))).map Grid.toRows)
private def box36640_6_gram4_run8 : Option (Grid 11) := box36640_6_gram4_run8Rows.map Grid.ofRows
private theorem box36640_6_gram4_run8_eq : (box36640_6_gram4_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073a0928092a452984290a170a182a971a9)) = box36640_6_gram4_run8 := by decide +kernel

private def box36640_6_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram4_run8.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073))).map Grid.toRows)
private def box36640_6_gram4_run16 : Option (Grid 11) := box36640_6_gram4_run16Rows.map Grid.ofRows
private theorem box36640_6_gram4_run16_eq : (box36640_6_gram4_run8.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073)) = box36640_6_gram4_run16 := by decide +kernel

private def box36640_6_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram4_run16.bind (run row36640Orientation.signs 6 0x80738092984290a170a1a761))).map Grid.toRows)
private def box36640_6_gram4_run24 : Option (Grid 11) := box36640_6_gram4_run24Rows.map Grid.ofRows
private theorem box36640_6_gram4_run24_eq : (box36640_6_gram4_run16.bind (run row36640Orientation.signs 6 0x80738092984290a170a1a761)) = box36640_6_gram4_run24 := by decide +kernel

private theorem box36640_6_gram4_run : box36640_6_gram3_left.bind (run row36640Orientation.signs 30 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073a0928092a452984290a170a182a971a9a265a96465a2a062a452a26560529651) = box36640_6_gram4_run24 :=
  run_from_eq row36640Orientation.signs 8 22 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073a0928092a452984290a170a182a971a9a265a96465a2a062a452a26560529651 box36640_6_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 14 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073a0928092a452984290a170a182a971a9 box36640_6_gram4_run8_eq (run_from_eq row36640Orientation.signs 8 6 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073 box36640_6_gram4_run16_eq (box36640_6_gram4_run24_eq)))

def box36640_6_gram4 : Tree 11 := .close 30 0x80738092984290a170a1a76171a0829082a9a09890a7a96470838073a0928092a452984290a170a182a971a9a265a96465a2a062a452a26560529651
private theorem box36640_6_gram4_checked : box36640_6_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram4_run (by decide +kernel)

private theorem box36640_6_gram5_run : box36640_6_gram3_right.bind (run row36640Orientation.signs 0 0x0) = box36640_6_gram3_right :=
  run_from_zero row36640Orientation.signs 0 box36640_6_gram3_right

private def box36640_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram3_right 0 0 5 6 (76528064878369) false).map Grid.toRows)
private def box36640_6_gram5_left : Option (Grid 11) := box36640_6_gram5_leftRows.map Grid.ofRows
private theorem box36640_6_gram5_left_eq : splitChild? row36640Orientation.signs box36640_6_gram3_right 0 0 5 6 (76528064878369) false = box36640_6_gram5_left := by decide +kernel

private def box36640_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram3_right 0 0 5 6 (76528064878369) true).map Grid.toRows)
private def box36640_6_gram5_right : Option (Grid 11) := box36640_6_gram5_rightRows.map Grid.ofRows
private theorem box36640_6_gram5_right_eq : splitChild? row36640Orientation.signs box36640_6_gram3_right 0 0 5 6 (76528064878369) true = box36640_6_gram5_right := by decide +kernel

private def box36640_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram5_left.bind (run row36640Orientation.signs 8 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a761904182a971a982a6a96492549651a0514051502142a6a465a2652165619496549651))).map Grid.toRows)
private def box36640_6_gram6_run0 : Option (Grid 11) := box36640_6_gram6_run0Rows.map Grid.ofRows
private theorem box36640_6_gram6_run0_eq : (box36640_6_gram5_left.bind (run row36640Orientation.signs 8 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a761904182a971a982a6a96492549651a0514051502142a6a465a2652165619496549651)) = box36640_6_gram6_run0 := by decide +kernel

private def box36640_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram6_run0.bind (run row36640Orientation.signs 8 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a761904182a971a982a6a96492549651a0514051))).map Grid.toRows)
private def box36640_6_gram6_run8 : Option (Grid 11) := box36640_6_gram6_run8Rows.map Grid.ofRows
private theorem box36640_6_gram6_run8_eq : (box36640_6_gram6_run0.bind (run row36640Orientation.signs 8 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a761904182a971a982a6a96492549651a0514051)) = box36640_6_gram6_run8 := by decide +kernel

private def box36640_6_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram6_run8.bind (run row36640Orientation.signs 8 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a7619041))).map Grid.toRows)
private def box36640_6_gram6_run16 : Option (Grid 11) := box36640_6_gram6_run16Rows.map Grid.ofRows
private theorem box36640_6_gram6_run16_eq : (box36640_6_gram6_run8.bind (run row36640Orientation.signs 8 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a7619041)) = box36640_6_gram6_run16 := by decide +kernel

private def box36640_6_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram6_run16.bind (run row36640Orientation.signs 8 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9))).map Grid.toRows)
private def box36640_6_gram6_run24 : Option (Grid 11) := box36640_6_gram6_run24Rows.map Grid.ofRows
private theorem box36640_6_gram6_run24_eq : (box36640_6_gram6_run16.bind (run row36640Orientation.signs 8 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9)) = box36640_6_gram6_run24 := by decide +kernel

private def box36640_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram6_run24.bind (run row36640Orientation.signs 6 0xa09890a7a0977083a0738073))).map Grid.toRows)
private def box36640_6_gram6_run32 : Option (Grid 11) := box36640_6_gram6_run32Rows.map Grid.ofRows
private theorem box36640_6_gram6_run32_eq : (box36640_6_gram6_run24.bind (run row36640Orientation.signs 6 0xa09890a7a0977083a0738073)) = box36640_6_gram6_run32 := by decide +kernel

private theorem box36640_6_gram6_run : box36640_6_gram5_left.bind (run row36640Orientation.signs 38 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a761904182a971a982a6a96492549651a0514051502142a6a465a2652165619496549651) = box36640_6_gram6_run32 :=
  run_from_eq row36640Orientation.signs 8 30 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a761904182a971a982a6a96492549651a0514051502142a6a465a2652165619496549651 box36640_6_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 22 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a761904182a971a982a6a96492549651a0514051 box36640_6_gram6_run8_eq (run_from_eq row36640Orientation.signs 8 14 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a7619041 box36640_6_gram6_run16_eq (run_from_eq row36640Orientation.signs 8 6 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9 box36640_6_gram6_run24_eq (box36640_6_gram6_run32_eq))))

def box36640_6_gram6 : Tree 11 := .close 38 0xa09890a7a0977083a07380738092984290a170a1a76171a0829071a9a398a09890837083a0928092a761904182a971a982a6a96492549651a0514051502142a6a465a2652165619496549651
private theorem box36640_6_gram6_checked : box36640_6_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram6_run (by decide +kernel)

private def box36640_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram5_right.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a35492a392a452a942405150213120321042a682a5a465a2652165619496549651))).map Grid.toRows)
private def box36640_6_gram7_run0 : Option (Grid 11) := box36640_6_gram7_run0Rows.map Grid.ofRows
private theorem box36640_6_gram7_run0_eq : (box36640_6_gram5_right.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a35492a392a452a942405150213120321042a682a5a465a2652165619496549651)) = box36640_6_gram7_run0 := by decide +kernel

private def box36640_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram7_run0.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a35492a392a452a9424051502131203210))).map Grid.toRows)
private def box36640_6_gram7_run8 : Option (Grid 11) := box36640_6_gram7_run8Rows.map Grid.ofRows
private theorem box36640_6_gram7_run8_eq : (box36640_6_gram7_run0.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a35492a392a452a9424051502131203210)) = box36640_6_gram7_run8 := by decide +kernel

private def box36640_6_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram7_run8.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a3))).map Grid.toRows)
private def box36640_6_gram7_run16 : Option (Grid 11) := box36640_6_gram7_run16Rows.map Grid.ofRows
private theorem box36640_6_gram7_run16_eq : (box36640_6_gram7_run8.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a3)) = box36640_6_gram7_run16 := by decide +kernel

private def box36640_6_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram7_run16.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8))).map Grid.toRows)
private def box36640_6_gram7_run24 : Option (Grid 11) := box36640_6_gram7_run24Rows.map Grid.ofRows
private theorem box36640_6_gram7_run24_eq : (box36640_6_gram7_run16.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8)) = box36640_6_gram7_run24 := by decide +kernel

private def box36640_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram7_run24.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a3976397938787939083))).map Grid.toRows)
private def box36640_6_gram7_run32 : Option (Grid 11) := box36640_6_gram7_run32Rows.map Grid.ofRows
private theorem box36640_6_gram7_run32_eq : (box36640_6_gram7_run24.bind (run row36640Orientation.signs 8 0x829782a6728686a587938693964385929842864285429342829043a8a3976397938787939083)) = box36640_6_gram7_run32 := by decide +kernel

private def box36640_6_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram7_run32.bind (run row36640Orientation.signs 8 0x829782a6728686a58793869396438592984286428542))).map Grid.toRows)
private def box36640_6_gram7_run40 : Option (Grid 11) := box36640_6_gram7_run40Rows.map Grid.ofRows
private theorem box36640_6_gram7_run40_eq : (box36640_6_gram7_run32.bind (run row36640Orientation.signs 8 0x829782a6728686a58793869396438592984286428542)) = box36640_6_gram7_run40 := by decide +kernel

private def box36640_6_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram7_run40.bind (run row36640Orientation.signs 3 0x829782a67286))).map Grid.toRows)
private def box36640_6_gram7_run48 : Option (Grid 11) := box36640_6_gram7_run48Rows.map Grid.ofRows
private theorem box36640_6_gram7_run48_eq : (box36640_6_gram7_run40.bind (run row36640Orientation.signs 3 0x829782a67286)) = box36640_6_gram7_run48 := by decide +kernel

private theorem box36640_6_gram7_run : box36640_6_gram5_right.bind (run row36640Orientation.signs 51 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a35492a392a452a942405150213120321042a682a5a465a2652165619496549651) = box36640_6_gram7_run48 :=
  run_from_eq row36640Orientation.signs 8 43 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a35492a392a452a942405150213120321042a682a5a465a2652165619496549651 box36640_6_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 35 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a35492a392a452a9424051502131203210 box36640_6_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 27 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a3 box36640_6_gram7_run16_eq (run_from_eq row36640Orientation.signs 8 19 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8 box36640_6_gram7_run24_eq (run_from_eq row36640Orientation.signs 8 11 0x829782a6728686a587938693964385929842864285429342829043a8a3976397938787939083 box36640_6_gram7_run32_eq (run_from_eq row36640Orientation.signs 8 3 0x829782a6728686a58793869396438592984286428542 box36640_6_gram7_run40_eq (box36640_6_gram7_run48_eq))))))

def box36640_6_gram7 : Tree 11 := .close 51 0x829782a6728686a587938693964385929842864285429342829043a8a397639793878793908380929342a7619041321082a971a943a8a39893876194a96496549254915487a35492a392a452a942405150213120321042a682a5a465a2652165619496549651
private theorem box36640_6_gram7_checked : box36640_6_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram7_run (by decide +kernel)

def box36640_6_gram5 : Tree 11 := .split 0 0x0 5 6 (76528064878369) box36640_6_gram6 box36640_6_gram7
private theorem box36640_6_gram5_checked : box36640_6_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram5_run box36640_6_gram5_left_eq box36640_6_gram5_right_eq box36640_6_gram6_checked box36640_6_gram7_checked

def box36640_6_gram3 : Tree 11 := .split 13 0x549190415021312032102194925491545491312021949154a452 5 6 (52388319975579) box36640_6_gram4 box36640_6_gram5
private theorem box36640_6_gram3_checked : box36640_6_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram3_run box36640_6_gram3_left_eq box36640_6_gram3_right_eq box36640_6_gram4_checked box36640_6_gram5_checked

private def box36640_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram2_right.bind (run row36640Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box36640_6_gram8_run0 : Option (Grid 11) := box36640_6_gram8_run0Rows.map Grid.ofRows
private theorem box36640_6_gram8_run0_eq : (box36640_6_gram2_right.bind (run row36640Orientation.signs 2 0x21949154)) = box36640_6_gram8_run0 := by decide +kernel

private theorem box36640_6_gram8_run : box36640_6_gram2_right.bind (run row36640Orientation.signs 2 0x21949154) = box36640_6_gram8_run0 :=
  box36640_6_gram8_run0_eq

private def box36640_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram8_run0 0 0 5 6 (52388319975579) false).map Grid.toRows)
private def box36640_6_gram8_left : Option (Grid 11) := box36640_6_gram8_leftRows.map Grid.ofRows
private theorem box36640_6_gram8_left_eq : splitChild? row36640Orientation.signs box36640_6_gram8_run0 0 0 5 6 (52388319975579) false = box36640_6_gram8_left := by decide +kernel

private def box36640_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram8_run0 0 0 5 6 (52388319975579) true).map Grid.toRows)
private def box36640_6_gram8_right : Option (Grid 11) := box36640_6_gram8_rightRows.map Grid.ofRows
private theorem box36640_6_gram8_right_eq : splitChild? row36640Orientation.signs box36640_6_gram8_run0 0 0 5 6 (52388319975579) true = box36640_6_gram8_right := by decide +kernel

private def box36640_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram8_left.bind (run row36640Orientation.signs 8 0x65a2a06260525021312082a621a6a2659651))).map Grid.toRows)
private def box36640_6_gram9_run0 : Option (Grid 11) := box36640_6_gram9_run0Rows.map Grid.ofRows
private theorem box36640_6_gram9_run0_eq : (box36640_6_gram8_left.bind (run row36640Orientation.signs 8 0x65a2a06260525021312082a621a6a2659651)) = box36640_6_gram9_run0 := by decide +kernel

private def box36640_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram9_run0.bind (run row36640Orientation.signs 1 0x65a2))).map Grid.toRows)
private def box36640_6_gram9_run8 : Option (Grid 11) := box36640_6_gram9_run8Rows.map Grid.ofRows
private theorem box36640_6_gram9_run8_eq : (box36640_6_gram9_run0.bind (run row36640Orientation.signs 1 0x65a2)) = box36640_6_gram9_run8 := by decide +kernel

private theorem box36640_6_gram9_run : box36640_6_gram8_left.bind (run row36640Orientation.signs 9 0x65a2a06260525021312082a621a6a2659651) = box36640_6_gram9_run8 :=
  run_from_eq row36640Orientation.signs 8 1 0x65a2a06260525021312082a621a6a2659651 box36640_6_gram9_run0_eq (box36640_6_gram9_run8_eq)

private def box36640_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram9_run8 0 0 4 5 (76528064878369) false).map Grid.toRows)
private def box36640_6_gram9_left : Option (Grid 11) := box36640_6_gram9_leftRows.map Grid.ofRows
private theorem box36640_6_gram9_left_eq : splitChild? row36640Orientation.signs box36640_6_gram9_run8 0 0 4 5 (76528064878369) false = box36640_6_gram9_left := by decide +kernel

private def box36640_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram9_run8 0 0 4 5 (76528064878369) true).map Grid.toRows)
private def box36640_6_gram9_right : Option (Grid 11) := box36640_6_gram9_rightRows.map Grid.ofRows
private theorem box36640_6_gram9_right_eq : splitChild? row36640Orientation.signs box36640_6_gram9_run8 0 0 4 5 (76528064878369) true = box36640_6_gram9_right := by decide +kernel

private def box36640_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram9_left.bind (run row36640Orientation.signs 8 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a09280929382984290a170a190513120321082a971a9a46571946194a96496549154a452))).map Grid.toRows)
private def box36640_6_gram10_run0 : Option (Grid 11) := box36640_6_gram10_run0Rows.map Grid.ofRows
private theorem box36640_6_gram10_run0_eq : (box36640_6_gram9_left.bind (run row36640Orientation.signs 8 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a09280929382984290a170a190513120321082a971a9a46571946194a96496549154a452)) = box36640_6_gram10_run0 := by decide +kernel

private def box36640_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram10_run0.bind (run row36640Orientation.signs 8 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a09280929382984290a170a190513120321082a9))).map Grid.toRows)
private def box36640_6_gram10_run8 : Option (Grid 11) := box36640_6_gram10_run8Rows.map Grid.ofRows
private theorem box36640_6_gram10_run8_eq : (box36640_6_gram10_run0.bind (run row36640Orientation.signs 8 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a09280929382984290a170a190513120321082a9)) = box36640_6_gram10_run8 := by decide +kernel

private def box36640_6_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram10_run8.bind (run row36640Orientation.signs 8 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a0928092))).map Grid.toRows)
private def box36640_6_gram10_run16 : Option (Grid 11) := box36640_6_gram10_run16Rows.map Grid.ofRows
private theorem box36640_6_gram10_run16_eq : (box36640_6_gram10_run8.bind (run row36640Orientation.signs 8 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a0928092)) = box36640_6_gram10_run16 := by decide +kernel

private def box36640_6_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram10_run16.bind (run row36640Orientation.signs 8 0x967393a163a1637171a031203210a3983298a098))).map Grid.toRows)
private def box36640_6_gram10_run24 : Option (Grid 11) := box36640_6_gram10_run24Rows.map Grid.ofRows
private theorem box36640_6_gram10_run24_eq : (box36640_6_gram10_run16.bind (run row36640Orientation.signs 8 0x967393a163a1637171a031203210a3983298a098)) = box36640_6_gram10_run24 := by decide +kernel

private def box36640_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram10_run24.bind (run row36640Orientation.signs 2 0x967393a1))).map Grid.toRows)
private def box36640_6_gram10_run32 : Option (Grid 11) := box36640_6_gram10_run32Rows.map Grid.ofRows
private theorem box36640_6_gram10_run32_eq : (box36640_6_gram10_run24.bind (run row36640Orientation.signs 2 0x967393a1)) = box36640_6_gram10_run32 := by decide +kernel

private theorem box36640_6_gram10_run : box36640_6_gram9_left.bind (run row36640Orientation.signs 34 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a09280929382984290a170a190513120321082a971a9a46571946194a96496549154a452) = box36640_6_gram10_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a09280929382984290a170a190513120321082a971a9a46571946194a96496549154a452 box36640_6_gram10_run0_eq (run_from_eq row36640Orientation.signs 8 18 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a09280929382984290a170a190513120321082a9 box36640_6_gram10_run8_eq (run_from_eq row36640Orientation.signs 8 10 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a0928092 box36640_6_gram10_run16_eq (run_from_eq row36640Orientation.signs 8 2 0x967393a163a1637171a031203210a3983298a098 box36640_6_gram10_run24_eq (box36640_6_gram10_run32_eq))))

def box36640_6_gram10 : Tree 11 := .close 34 0x967393a163a1637171a031203210a3983298a09890a79387a964215487938073a09280929382984290a170a190513120321082a971a9a46571946194a96496549154a452
private theorem box36640_6_gram10_checked : box36640_6_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram10_run (by decide +kernel)

private def box36640_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram9_right.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a062605265a170a1502171303120321071a921a6a16571946194a96496549154a4524251))).map Grid.toRows)
private def box36640_6_gram11_run0 : Option (Grid 11) := box36640_6_gram11_run0Rows.map Grid.ofRows
private theorem box36640_6_gram11_run0_eq : (box36640_6_gram9_right.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a062605265a170a1502171303120321071a921a6a16571946194a96496549154a4524251)) = box36640_6_gram11_run0 := by decide +kernel

private def box36640_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram11_run0.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a062605265a170a1502171303120321071a921a6))).map Grid.toRows)
private def box36640_6_gram11_run8 : Option (Grid 11) := box36640_6_gram11_run8Rows.map Grid.ofRows
private theorem box36640_6_gram11_run8_eq : (box36640_6_gram11_run0.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a062605265a170a1502171303120321071a921a6)) = box36640_6_gram11_run8 := by decide +kernel

private def box36640_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram11_run8.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a0626052))).map Grid.toRows)
private def box36640_6_gram11_run16 : Option (Grid 11) := box36640_6_gram11_run16Rows.map Grid.ofRows
private theorem box36640_6_gram11_run16_eq : (box36640_6_gram11_run8.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a0626052)) = box36640_6_gram11_run16 := by decide +kernel

private def box36640_6_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram11_run16.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a9))).map Grid.toRows)
private def box36640_6_gram11_run24 : Option (Grid 11) := box36640_6_gram11_run24Rows.map Grid.ofRows
private theorem box36640_6_gram11_run24_eq : (box36640_6_gram11_run16.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a9)) = box36640_6_gram11_run24 := by decide +kernel

private def box36640_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram11_run24.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a964))).map Grid.toRows)
private def box36640_6_gram11_run32 : Option (Grid 11) := box36640_6_gram11_run32Rows.map Grid.ofRows
private theorem box36640_6_gram11_run32_eq : (box36640_6_gram11_run24.bind (run row36640Orientation.signs 8 0xa7313120321071a931a993a8a39832989387a964)) = box36640_6_gram11_run32 := by decide +kernel

private def box36640_6_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram11_run32.bind (run row36640Orientation.signs 2 0xa7313120))).map Grid.toRows)
private def box36640_6_gram11_run40 : Option (Grid 11) := box36640_6_gram11_run40Rows.map Grid.ofRows
private theorem box36640_6_gram11_run40_eq : (box36640_6_gram11_run32.bind (run row36640Orientation.signs 2 0xa7313120)) = box36640_6_gram11_run40 := by decide +kernel

private theorem box36640_6_gram11_run : box36640_6_gram9_right.bind (run row36640Orientation.signs 42 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a062605265a170a1502171303120321071a921a6a16571946194a96496549154a4524251) = box36640_6_gram11_run40 :=
  run_from_eq row36640Orientation.signs 8 34 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a062605265a170a1502171303120321071a921a6a16571946194a96496549154a4524251 box36640_6_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 26 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a062605265a170a1502171303120321071a921a6 box36640_6_gram11_run8_eq (run_from_eq row36640Orientation.signs 8 18 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a0626052 box36640_6_gram11_run16_eq (run_from_eq row36640Orientation.signs 8 10 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a9 box36640_6_gram11_run24_eq (run_from_eq row36640Orientation.signs 8 2 0xa7313120321071a931a993a8a39832989387a964 box36640_6_gram11_run32_eq (box36640_6_gram11_run40_eq)))))

def box36640_6_gram11 : Tree 11 := .close 42 0xa7313120321071a931a993a8a39832989387a96487a39842a371a76171a03120321082a971a9a39842a6a465a265a165a062605265a170a1502171303120321071a921a6a16571946194a96496549154a4524251
private theorem box36640_6_gram11_checked : box36640_6_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram11_run (by decide +kernel)

def box36640_6_gram9 : Tree 11 := .split 9 0x65a2a06260525021312082a621a6a2659651 4 5 (76528064878369) box36640_6_gram10 box36640_6_gram11
private theorem box36640_6_gram9_checked : box36640_6_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram9_run box36640_6_gram9_left_eq box36640_6_gram9_right_eq box36640_6_gram10_checked box36640_6_gram11_checked

private theorem box36640_6_gram12_run : box36640_6_gram8_right.bind (run row36640Orientation.signs 0 0x0) = box36640_6_gram8_right :=
  run_from_zero row36640Orientation.signs 0 box36640_6_gram8_right

private def box36640_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram8_right 0 0 4 5 (76528064878369) false).map Grid.toRows)
private def box36640_6_gram12_left : Option (Grid 11) := box36640_6_gram12_leftRows.map Grid.ofRows
private theorem box36640_6_gram12_left_eq : splitChild? row36640Orientation.signs box36640_6_gram8_right 0 0 4 5 (76528064878369) false = box36640_6_gram12_left := by decide +kernel

private def box36640_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram8_right 0 0 4 5 (76528064878369) true).map Grid.toRows)
private def box36640_6_gram12_right : Option (Grid 11) := box36640_6_gram12_rightRows.map Grid.ofRows
private theorem box36640_6_gram12_right_eq : splitChild? row36640Orientation.signs box36640_6_gram8_right 0 0 4 5 (76528064878369) true = box36640_6_gram12_right := by decide +kernel

private def box36640_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram12_left.bind (run row36640Orientation.signs 8 0x32103120321031203210312032103120965191542154a452))).map Grid.toRows)
private def box36640_6_gram13_run0 : Option (Grid 11) := box36640_6_gram13_run0Rows.map Grid.ofRows
private theorem box36640_6_gram13_run0_eq : (box36640_6_gram12_left.bind (run row36640Orientation.signs 8 0x32103120321031203210312032103120965191542154a452)) = box36640_6_gram13_run0 := by decide +kernel

private def box36640_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram13_run0.bind (run row36640Orientation.signs 4 0x3210312032103120))).map Grid.toRows)
private def box36640_6_gram13_run8 : Option (Grid 11) := box36640_6_gram13_run8Rows.map Grid.ofRows
private theorem box36640_6_gram13_run8_eq : (box36640_6_gram13_run0.bind (run row36640Orientation.signs 4 0x3210312032103120)) = box36640_6_gram13_run8 := by decide +kernel

private theorem box36640_6_gram13_run : box36640_6_gram12_left.bind (run row36640Orientation.signs 12 0x32103120321031203210312032103120965191542154a452) = box36640_6_gram13_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x32103120321031203210312032103120965191542154a452 box36640_6_gram13_run0_eq (box36640_6_gram13_run8_eq)

private def box36640_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram13_run8 0 0 5 6 (76528064878369) false).map Grid.toRows)
private def box36640_6_gram13_left : Option (Grid 11) := box36640_6_gram13_leftRows.map Grid.ofRows
private theorem box36640_6_gram13_left_eq : splitChild? row36640Orientation.signs box36640_6_gram13_run8 0 0 5 6 (76528064878369) false = box36640_6_gram13_left := by decide +kernel

private def box36640_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram13_run8 0 0 5 6 (76528064878369) true).map Grid.toRows)
private def box36640_6_gram13_right : Option (Grid 11) := box36640_6_gram13_rightRows.map Grid.ofRows
private theorem box36640_6_gram13_right_eq : splitChild? row36640Orientation.signs box36640_6_gram13_run8 0 0 5 6 (76528064878369) true = box36640_6_gram13_right := by decide +kernel

private def box36640_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram13_left.bind (run row36640Orientation.signs 8 0x63976394936443a8938787a3a361a3986397938282a9a96482a6a465a26561949654))).map Grid.toRows)
private def box36640_6_gram14_run0 : Option (Grid 11) := box36640_6_gram14_run0Rows.map Grid.ofRows
private theorem box36640_6_gram14_run0_eq : (box36640_6_gram13_left.bind (run row36640Orientation.signs 8 0x63976394936443a8938787a3a361a3986397938282a9a96482a6a465a26561949654)) = box36640_6_gram14_run0 := by decide +kernel

private def box36640_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram14_run0.bind (run row36640Orientation.signs 8 0x63976394936443a8938787a3a361a3986397))).map Grid.toRows)
private def box36640_6_gram14_run8 : Option (Grid 11) := box36640_6_gram14_run8Rows.map Grid.ofRows
private theorem box36640_6_gram14_run8_eq : (box36640_6_gram14_run0.bind (run row36640Orientation.signs 8 0x63976394936443a8938787a3a361a3986397)) = box36640_6_gram14_run8 := by decide +kernel

private def box36640_6_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram14_run8.bind (run row36640Orientation.signs 1 0x6397))).map Grid.toRows)
private def box36640_6_gram14_run16 : Option (Grid 11) := box36640_6_gram14_run16Rows.map Grid.ofRows
private theorem box36640_6_gram14_run16_eq : (box36640_6_gram14_run8.bind (run row36640Orientation.signs 1 0x6397)) = box36640_6_gram14_run16 := by decide +kernel

private theorem box36640_6_gram14_run : box36640_6_gram13_left.bind (run row36640Orientation.signs 17 0x63976394936443a8938787a3a361a3986397938282a9a96482a6a465a26561949654) = box36640_6_gram14_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0x63976394936443a8938787a3a361a3986397938282a9a96482a6a465a26561949654 box36640_6_gram14_run0_eq (run_from_eq row36640Orientation.signs 8 1 0x63976394936443a8938787a3a361a3986397 box36640_6_gram14_run8_eq (box36640_6_gram14_run16_eq))

def box36640_6_gram14 : Tree 11 := .close 17 0x63976394936443a8938787a3a361a3986397938282a9a96482a6a465a26561949654
private theorem box36640_6_gram14_checked : box36640_6_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram14_run (by decide +kernel)

private def box36640_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram13_right.bind (run row36640Orientation.signs 8 0x964343a86397a387938787939342a36143a86397a392a452934243a842a6a964a392a45242a6a965a465a265a16561949654))).map Grid.toRows)
private def box36640_6_gram15_run0 : Option (Grid 11) := box36640_6_gram15_run0Rows.map Grid.ofRows
private theorem box36640_6_gram15_run0_eq : (box36640_6_gram13_right.bind (run row36640Orientation.signs 8 0x964343a86397a387938787939342a36143a86397a392a452934243a842a6a964a392a45242a6a965a465a265a16561949654)) = box36640_6_gram15_run0 := by decide +kernel

private def box36640_6_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram15_run0.bind (run row36640Orientation.signs 8 0x964343a86397a387938787939342a36143a86397a392a452934243a842a6a964a392))).map Grid.toRows)
private def box36640_6_gram15_run8 : Option (Grid 11) := box36640_6_gram15_run8Rows.map Grid.ofRows
private theorem box36640_6_gram15_run8_eq : (box36640_6_gram15_run0.bind (run row36640Orientation.signs 8 0x964343a86397a387938787939342a36143a86397a392a452934243a842a6a964a392)) = box36640_6_gram15_run8 := by decide +kernel

private def box36640_6_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram15_run8.bind (run row36640Orientation.signs 8 0x964343a86397a387938787939342a36143a8))).map Grid.toRows)
private def box36640_6_gram15_run16 : Option (Grid 11) := box36640_6_gram15_run16Rows.map Grid.ofRows
private theorem box36640_6_gram15_run16_eq : (box36640_6_gram15_run8.bind (run row36640Orientation.signs 8 0x964343a86397a387938787939342a36143a8)) = box36640_6_gram15_run16 := by decide +kernel

private def box36640_6_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram15_run16.bind (run row36640Orientation.signs 1 0x9643))).map Grid.toRows)
private def box36640_6_gram15_run24 : Option (Grid 11) := box36640_6_gram15_run24Rows.map Grid.ofRows
private theorem box36640_6_gram15_run24_eq : (box36640_6_gram15_run16.bind (run row36640Orientation.signs 1 0x9643)) = box36640_6_gram15_run24 := by decide +kernel

private theorem box36640_6_gram15_run : box36640_6_gram13_right.bind (run row36640Orientation.signs 25 0x964343a86397a387938787939342a36143a86397a392a452934243a842a6a964a392a45242a6a965a465a265a16561949654) = box36640_6_gram15_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0x964343a86397a387938787939342a36143a86397a392a452934243a842a6a964a392a45242a6a965a465a265a16561949654 box36640_6_gram15_run0_eq (run_from_eq row36640Orientation.signs 8 9 0x964343a86397a387938787939342a36143a86397a392a452934243a842a6a964a392 box36640_6_gram15_run8_eq (run_from_eq row36640Orientation.signs 8 1 0x964343a86397a387938787939342a36143a8 box36640_6_gram15_run16_eq (box36640_6_gram15_run24_eq)))

def box36640_6_gram15 : Tree 11 := .close 25 0x964343a86397a387938787939342a36143a86397a392a452934243a842a6a964a392a45242a6a965a465a265a16561949654
private theorem box36640_6_gram15_checked : box36640_6_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram15_run (by decide +kernel)

def box36640_6_gram13 : Tree 11 := .split 12 0x32103120321031203210312032103120965191542154a452 5 6 (76528064878369) box36640_6_gram14 box36640_6_gram15
private theorem box36640_6_gram13_checked : box36640_6_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram13_run box36640_6_gram13_left_eq box36640_6_gram13_right_eq box36640_6_gram14_checked box36640_6_gram15_checked

private def box36640_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram12_right.bind (run row36640Orientation.signs 4 0x7194746586549154))).map Grid.toRows)
private def box36640_6_gram16_run0 : Option (Grid 11) := box36640_6_gram16_run0Rows.map Grid.ofRows
private theorem box36640_6_gram16_run0_eq : (box36640_6_gram12_right.bind (run row36640Orientation.signs 4 0x7194746586549154)) = box36640_6_gram16_run0 := by decide +kernel

private theorem box36640_6_gram16_run : box36640_6_gram12_right.bind (run row36640Orientation.signs 4 0x7194746586549154) = box36640_6_gram16_run0 :=
  box36640_6_gram16_run0_eq

private def box36640_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram16_run0 0 0 5 6 (76528064878369) false).map Grid.toRows)
private def box36640_6_gram16_left : Option (Grid 11) := box36640_6_gram16_leftRows.map Grid.ofRows
private theorem box36640_6_gram16_left_eq : splitChild? row36640Orientation.signs box36640_6_gram16_run0 0 0 5 6 (76528064878369) false = box36640_6_gram16_left := by decide +kernel

private def box36640_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram16_run0 0 0 5 6 (76528064878369) true).map Grid.toRows)
private def box36640_6_gram16_right : Option (Grid 11) := box36640_6_gram16_rightRows.map Grid.ofRows
private theorem box36640_6_gram16_right_eq : splitChild? row36640Orientation.signs box36640_6_gram16_run0 0 0 5 6 (76528064878369) true = box36640_6_gram16_right := by decide +kernel

private def box36640_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram16_left.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a96496513120321042a6a46521656194a45296513120321082a6a2652165619496549651))).map Grid.toRows)
private def box36640_6_gram17_run0 : Option (Grid 11) := box36640_6_gram17_run0Rows.map Grid.ofRows
private theorem box36640_6_gram17_run0_eq : (box36640_6_gram16_left.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a96496513120321042a6a46521656194a45296513120321082a6a2652165619496549651)) = box36640_6_gram17_run0 := by decide +kernel

private def box36640_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram17_run0.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a96496513120321042a6a46521656194a4529651))).map Grid.toRows)
private def box36640_6_gram17_run8 : Option (Grid 11) := box36640_6_gram17_run8Rows.map Grid.ofRows
private theorem box36640_6_gram17_run8_eq : (box36640_6_gram17_run0.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a96496513120321042a6a46521656194a4529651)) = box36640_6_gram17_run8 := by decide +kernel

private def box36640_6_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram17_run8.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a9649651))).map Grid.toRows)
private def box36640_6_gram17_run16 : Option (Grid 11) := box36640_6_gram17_run16Rows.map Grid.ofRows
private theorem box36640_6_gram17_run16_eq : (box36640_6_gram17_run8.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a9649651)) = box36640_6_gram17_run16 := by decide +kernel

private def box36640_6_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram17_run16.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051))).map Grid.toRows)
private def box36640_6_gram17_run24 : Option (Grid 11) := box36640_6_gram17_run24Rows.map Grid.ofRows
private theorem box36640_6_gram17_run24_eq : (box36640_6_gram17_run16.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051)) = box36640_6_gram17_run24 := by decide +kernel

private def box36640_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram17_run24.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a371))).map Grid.toRows)
private def box36640_6_gram17_run32 : Option (Grid 11) := box36640_6_gram17_run32Rows.map Grid.ofRows
private theorem box36640_6_gram17_run32_eq : (box36640_6_gram17_run24.bind (run row36640Orientation.signs 8 0x31203210938787a37183a0626052a371)) = box36640_6_gram17_run32 := by decide +kernel

private theorem box36640_6_gram17_run : box36640_6_gram16_left.bind (run row36640Orientation.signs 40 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a96496513120321042a6a46521656194a45296513120321082a6a2652165619496549651) = box36640_6_gram17_run32 :=
  run_from_eq row36640Orientation.signs 8 32 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a96496513120321042a6a46521656194a45296513120321082a6a2652165619496549651 box36640_6_gram17_run0_eq (run_from_eq row36640Orientation.signs 8 24 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a96496513120321042a6a46521656194a4529651 box36640_6_gram17_run8_eq (run_from_eq row36640Orientation.signs 8 16 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a9649651 box36640_6_gram17_run16_eq (run_from_eq row36640Orientation.signs 8 8 0x31203210938787a37183a0626052a3713120321081a671966194718396519051 box36640_6_gram17_run24_eq (box36640_6_gram17_run32_eq))))

private def box36640_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram17_run32 0 0 4 5 (88597937329764) false).map Grid.toRows)
private def box36640_6_gram17_left : Option (Grid 11) := box36640_6_gram17_leftRows.map Grid.ofRows
private theorem box36640_6_gram17_left_eq : splitChild? row36640Orientation.signs box36640_6_gram17_run32 0 0 4 5 (88597937329764) false = box36640_6_gram17_left := by decide +kernel

private def box36640_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram17_run32 0 0 4 5 (88597937329764) true).map Grid.toRows)
private def box36640_6_gram17_right : Option (Grid 11) := box36640_6_gram17_rightRows.map Grid.ofRows
private theorem box36640_6_gram17_right_eq : splitChild? row36640Orientation.signs box36640_6_gram17_run32 0 0 4 5 (88597937329764) true = box36640_6_gram17_right := by decide +kernel

private def box36640_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram17_left.bind (run row36640Orientation.signs 8 0x3210329893a731a7a3843184a964439243829842321082a931a943a8a39842a681a67196a465a265a1656194a964965486549254915465424251))).map Grid.toRows)
private def box36640_6_gram18_run0 : Option (Grid 11) := box36640_6_gram18_run0Rows.map Grid.ofRows
private theorem box36640_6_gram18_run0_eq : (box36640_6_gram17_left.bind (run row36640Orientation.signs 8 0x3210329893a731a7a3843184a964439243829842321082a931a943a8a39842a681a67196a465a265a1656194a964965486549254915465424251)) = box36640_6_gram18_run0 := by decide +kernel

private def box36640_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram18_run0.bind (run row36640Orientation.signs 8 0x3210329893a731a7a3843184a964439243829842321082a931a943a8a39842a681a67196a465a265a165))).map Grid.toRows)
private def box36640_6_gram18_run8 : Option (Grid 11) := box36640_6_gram18_run8Rows.map Grid.ofRows
private theorem box36640_6_gram18_run8_eq : (box36640_6_gram18_run0.bind (run row36640Orientation.signs 8 0x3210329893a731a7a3843184a964439243829842321082a931a943a8a39842a681a67196a465a265a165)) = box36640_6_gram18_run8 := by decide +kernel

private def box36640_6_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram18_run8.bind (run row36640Orientation.signs 8 0x3210329893a731a7a3843184a964439243829842321082a931a9))).map Grid.toRows)
private def box36640_6_gram18_run16 : Option (Grid 11) := box36640_6_gram18_run16Rows.map Grid.ofRows
private theorem box36640_6_gram18_run16_eq : (box36640_6_gram18_run8.bind (run row36640Orientation.signs 8 0x3210329893a731a7a3843184a964439243829842321082a931a9)) = box36640_6_gram18_run16 := by decide +kernel

private def box36640_6_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram18_run16.bind (run row36640Orientation.signs 5 0x3210329893a731a7a384))).map Grid.toRows)
private def box36640_6_gram18_run24 : Option (Grid 11) := box36640_6_gram18_run24Rows.map Grid.ofRows
private theorem box36640_6_gram18_run24_eq : (box36640_6_gram18_run16.bind (run row36640Orientation.signs 5 0x3210329893a731a7a384)) = box36640_6_gram18_run24 := by decide +kernel

private theorem box36640_6_gram18_run : box36640_6_gram17_left.bind (run row36640Orientation.signs 29 0x3210329893a731a7a3843184a964439243829842321082a931a943a8a39842a681a67196a465a265a1656194a964965486549254915465424251) = box36640_6_gram18_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0x3210329893a731a7a3843184a964439243829842321082a931a943a8a39842a681a67196a465a265a1656194a964965486549254915465424251 box36640_6_gram18_run0_eq (run_from_eq row36640Orientation.signs 8 13 0x3210329893a731a7a3843184a964439243829842321082a931a943a8a39842a681a67196a465a265a165 box36640_6_gram18_run8_eq (run_from_eq row36640Orientation.signs 8 5 0x3210329893a731a7a3843184a964439243829842321082a931a9 box36640_6_gram18_run16_eq (box36640_6_gram18_run24_eq)))

def box36640_6_gram18 : Tree 11 := .close 29 0x3210329893a731a7a3843184a964439243829842321082a931a943a8a39842a681a67196a465a265a1656194a964965486549254915465424251
private theorem box36640_6_gram18_checked : box36640_6_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram18_run (by decide +kernel)

private def box36640_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram17_right.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465a165216572946194a96498649654865492548254915487a370a1a37142518541))).map Grid.toRows)
private def box36640_6_gram19_run0 : Option (Grid 11) := box36640_6_gram19_run0Rows.map Grid.ofRows
private theorem box36640_6_gram19_run0_eq : (box36640_6_gram17_right.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465a165216572946194a96498649654865492548254915487a370a1a37142518541)) = box36640_6_gram19_run0 := by decide +kernel

private def box36640_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram19_run0.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465a165216572946194a964986496548654))).map Grid.toRows)
private def box36640_6_gram19_run8 : Option (Grid 11) := box36640_6_gram19_run8Rows.map Grid.ofRows
private theorem box36640_6_gram19_run8_eq : (box36640_6_gram19_run0.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465a165216572946194a964986496548654)) = box36640_6_gram19_run8 := by decide +kernel

private def box36640_6_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram19_run8.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465))).map Grid.toRows)
private def box36640_6_gram19_run16 : Option (Grid 11) := box36640_6_gram19_run16Rows.map Grid.ofRows
private theorem box36640_6_gram19_run16_eq : (box36640_6_gram19_run8.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465)) = box36640_6_gram19_run16 := by decide +kernel

private def box36640_6_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram19_run16.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a761965192514051854190215021713031203210))).map Grid.toRows)
private def box36640_6_gram19_run24 : Option (Grid 11) := box36640_6_gram19_run24Rows.map Grid.ofRows
private theorem box36640_6_gram19_run24_eq : (box36640_6_gram19_run16.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a761965192514051854190215021713031203210)) = box36640_6_gram19_run24 := by decide +kernel

private def box36640_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram19_run24.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a7619651))).map Grid.toRows)
private def box36640_6_gram19_run32 : Option (Grid 11) := box36640_6_gram19_run32Rows.map Grid.ofRows
private theorem box36640_6_gram19_run32_eq : (box36640_6_gram19_run24.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a7619651)) = box36640_6_gram19_run32 := by decide +kernel

private def box36640_6_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram19_run32.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382))).map Grid.toRows)
private def box36640_6_gram19_run40 : Option (Grid 11) := box36640_6_gram19_run40Rows.map Grid.ofRows
private theorem box36640_6_gram19_run40_eq : (box36640_6_gram19_run32.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382)) = box36640_6_gram19_run40 := by decide +kernel

private def box36640_6_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram19_run40.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093))).map Grid.toRows)
private def box36640_6_gram19_run48 : Option (Grid 11) := box36640_6_gram19_run48Rows.map Grid.ofRows
private theorem box36640_6_gram19_run48_eq : (box36640_6_gram19_run40.bind (run row36640Orientation.signs 8 0x209890a782a686a4a084a9649864865492548093)) = box36640_6_gram19_run48 := by decide +kernel

private def box36640_6_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram19_run48.bind (run row36640Orientation.signs 2 0x209890a7))).map Grid.toRows)
private def box36640_6_gram19_run56 : Option (Grid 11) := box36640_6_gram19_run56Rows.map Grid.ofRows
private theorem box36640_6_gram19_run56_eq : (box36640_6_gram19_run48.bind (run row36640Orientation.signs 2 0x209890a7)) = box36640_6_gram19_run56 := by decide +kernel

private theorem box36640_6_gram19_run : box36640_6_gram17_right.bind (run row36640Orientation.signs 58 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465a165216572946194a96498649654865492548254915487a370a1a37142518541) = box36640_6_gram19_run56 :=
  run_from_eq row36640Orientation.signs 8 50 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465a165216572946194a96498649654865492548254915487a370a1a37142518541 box36640_6_gram19_run0_eq (run_from_eq row36640Orientation.signs 8 42 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465a165216572946194a964986496548654 box36640_6_gram19_run8_eq (run_from_eq row36640Orientation.signs 8 34 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465 box36640_6_gram19_run16_eq (run_from_eq row36640Orientation.signs 8 26 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a761965192514051854190215021713031203210 box36640_6_gram19_run24_eq (run_from_eq row36640Orientation.signs 8 18 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a7619651 box36640_6_gram19_run32_eq (run_from_eq row36640Orientation.signs 8 10 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382 box36640_6_gram19_run40_eq (run_from_eq row36640Orientation.signs 8 2 0x209890a782a686a4a084a9649864865492548093 box36640_6_gram19_run48_eq (box36640_6_gram19_run56_eq)))))))

def box36640_6_gram19 : Tree 11 := .close 58 0x209890a782a686a4a084a9649864865492548093a4838273907380734392809293824382a05298429042504270a1a371a76196519251405185419021502171303120321082a931a943a8a39842a681a67196a465a165216572946194a96498649654865492548254915487a370a1a37142518541
private theorem box36640_6_gram19_checked : box36640_6_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram19_run (by decide +kernel)

def box36640_6_gram17 : Tree 11 := .split 40 0x31203210938787a37183a0626052a3713120321081a671966194718396519051502131203210a39881a66194a96496513120321042a6a46521656194a45296513120321082a6a2652165619496549651 4 5 (88597937329764) box36640_6_gram18 box36640_6_gram19
private theorem box36640_6_gram17_checked : box36640_6_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram17_run box36640_6_gram17_left_eq box36640_6_gram17_right_eq box36640_6_gram18_checked box36640_6_gram19_checked

private def box36640_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram16_right.bind (run row36640Orientation.signs 8 0x938787a3a392312032103120321081a621a6a975759461949654965131207465a26586546154))).map Grid.toRows)
private def box36640_6_gram20_run0 : Option (Grid 11) := box36640_6_gram20_run0Rows.map Grid.ofRows
private theorem box36640_6_gram20_run0_eq : (box36640_6_gram16_right.bind (run row36640Orientation.signs 8 0x938787a3a392312032103120321081a621a6a975759461949654965131207465a26586546154)) = box36640_6_gram20_run0 := by decide +kernel

private def box36640_6_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram20_run0.bind (run row36640Orientation.signs 8 0x938787a3a392312032103120321081a621a6a9757594))).map Grid.toRows)
private def box36640_6_gram20_run8 : Option (Grid 11) := box36640_6_gram20_run8Rows.map Grid.ofRows
private theorem box36640_6_gram20_run8_eq : (box36640_6_gram20_run0.bind (run row36640Orientation.signs 8 0x938787a3a392312032103120321081a621a6a9757594)) = box36640_6_gram20_run8 := by decide +kernel

private def box36640_6_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram20_run8.bind (run row36640Orientation.signs 3 0x938787a3a392))).map Grid.toRows)
private def box36640_6_gram20_run16 : Option (Grid 11) := box36640_6_gram20_run16Rows.map Grid.ofRows
private theorem box36640_6_gram20_run16_eq : (box36640_6_gram20_run8.bind (run row36640Orientation.signs 3 0x938787a3a392)) = box36640_6_gram20_run16 := by decide +kernel

private theorem box36640_6_gram20_run : box36640_6_gram16_right.bind (run row36640Orientation.signs 19 0x938787a3a392312032103120321081a621a6a975759461949654965131207465a26586546154) = box36640_6_gram20_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0x938787a3a392312032103120321081a621a6a975759461949654965131207465a26586546154 box36640_6_gram20_run0_eq (run_from_eq row36640Orientation.signs 8 3 0x938787a3a392312032103120321081a621a6a9757594 box36640_6_gram20_run8_eq (box36640_6_gram20_run16_eq))

private def box36640_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram20_run16 0 0 4 5 (88597937329764) false).map Grid.toRows)
private def box36640_6_gram20_left : Option (Grid 11) := box36640_6_gram20_leftRows.map Grid.ofRows
private theorem box36640_6_gram20_left_eq : splitChild? row36640Orientation.signs box36640_6_gram20_run16 0 0 4 5 (88597937329764) false = box36640_6_gram20_left := by decide +kernel

private def box36640_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram20_run16 0 0 4 5 (88597937329764) true).map Grid.toRows)
private def box36640_6_gram20_right : Option (Grid 11) := box36640_6_gram20_rightRows.map Grid.ofRows
private theorem box36640_6_gram20_right_eq : splitChild? row36640Orientation.signs box36640_6_gram20_run16 0 0 4 5 (88597937329764) true = box36640_6_gram20_right := by decide +kernel

private def box36640_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram20_left.bind (run row36640Orientation.signs 8 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251534143a882a642a621a67196a465a16571946194965482549154a45242518541))).map Grid.toRows)
private def box36640_6_gram21_run0 : Option (Grid 11) := box36640_6_gram21_run0Rows.map Grid.ofRows
private theorem box36640_6_gram21_run0_eq : (box36640_6_gram20_left.bind (run row36640Orientation.signs 8 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251534143a882a642a621a67196a465a16571946194965482549154a45242518541)) = box36640_6_gram21_run0 := by decide +kernel

private def box36640_6_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram21_run0.bind (run row36640Orientation.signs 8 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251534143a882a642a621a67196a465a165))).map Grid.toRows)
private def box36640_6_gram21_run8 : Option (Grid 11) := box36640_6_gram21_run8Rows.map Grid.ofRows
private theorem box36640_6_gram21_run8_eq : (box36640_6_gram21_run0.bind (run row36640Orientation.signs 8 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251534143a882a642a621a67196a465a165)) = box36640_6_gram21_run8 := by decide +kernel

private def box36640_6_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram21_run8.bind (run row36640Orientation.signs 8 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251))).map Grid.toRows)
private def box36640_6_gram21_run16 : Option (Grid 11) := box36640_6_gram21_run16Rows.map Grid.ofRows
private theorem box36640_6_gram21_run16_eq : (box36640_6_gram21_run8.bind (run row36640Orientation.signs 8 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251)) = box36640_6_gram21_run16 := by decide +kernel

private def box36640_6_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram21_run16.bind (run row36640Orientation.signs 8 0x32103298938782a63196a26586a461949164965486546354925487a34392))).map Grid.toRows)
private def box36640_6_gram21_run24 : Option (Grid 11) := box36640_6_gram21_run24Rows.map Grid.ofRows
private theorem box36640_6_gram21_run24_eq : (box36640_6_gram21_run16.bind (run row36640Orientation.signs 8 0x32103298938782a63196a26586a461949164965486546354925487a34392)) = box36640_6_gram21_run24 := by decide +kernel

private def box36640_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram21_run24.bind (run row36640Orientation.signs 7 0x32103298938782a63196a26586a4))).map Grid.toRows)
private def box36640_6_gram21_run32 : Option (Grid 11) := box36640_6_gram21_run32Rows.map Grid.ofRows
private theorem box36640_6_gram21_run32_eq : (box36640_6_gram21_run24.bind (run row36640Orientation.signs 7 0x32103298938782a63196a26586a4)) = box36640_6_gram21_run32 := by decide +kernel

private theorem box36640_6_gram21_run : box36640_6_gram20_left.bind (run row36640Orientation.signs 39 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251534143a882a642a621a67196a465a16571946194965482549154a45242518541) = box36640_6_gram21_run32 :=
  run_from_eq row36640Orientation.signs 8 31 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251534143a882a642a621a67196a465a16571946194965482549154a45242518541 box36640_6_gram21_run0_eq (run_from_eq row36640Orientation.signs 8 23 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251534143a882a642a621a67196a465a165 box36640_6_gram21_run8_eq (run_from_eq row36640Orientation.signs 8 15 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251 box36640_6_gram21_run16_eq (run_from_eq row36640Orientation.signs 8 7 0x32103298938782a63196a26586a461949164965486546354925487a34392 box36640_6_gram21_run24_eq (box36640_6_gram21_run32_eq))))

def box36640_6_gram21 : Tree 11 := .close 39 0x32103298938782a63196a26586a461949164965486546354925487a34392a45261529842654293425342a3719251534143a882a642a621a67196a465a16571946194965482549154a45242518541
private theorem box36640_6_gram21_checked : box36640_6_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram21_run (by decide +kernel)

private def box36640_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram20_right.bind (run row36640Orientation.signs 8 0x63916371634171303120329882a69654865492548254915442518541))).map Grid.toRows)
private def box36640_6_gram22_run0 : Option (Grid 11) := box36640_6_gram22_run0Rows.map Grid.ofRows
private theorem box36640_6_gram22_run0_eq : (box36640_6_gram20_right.bind (run row36640Orientation.signs 8 0x63916371634171303120329882a69654865492548254915442518541)) = box36640_6_gram22_run0 := by decide +kernel

private def box36640_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram22_run0.bind (run row36640Orientation.signs 6 0x639163716341713031203298))).map Grid.toRows)
private def box36640_6_gram22_run8 : Option (Grid 11) := box36640_6_gram22_run8Rows.map Grid.ofRows
private theorem box36640_6_gram22_run8_eq : (box36640_6_gram22_run0.bind (run row36640Orientation.signs 6 0x639163716341713031203298)) = box36640_6_gram22_run8 := by decide +kernel

private theorem box36640_6_gram22_run : box36640_6_gram20_right.bind (run row36640Orientation.signs 14 0x63916371634171303120329882a69654865492548254915442518541) = box36640_6_gram22_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x63916371634171303120329882a69654865492548254915442518541 box36640_6_gram22_run0_eq (box36640_6_gram22_run8_eq)

def box36640_6_gram22 : Tree 11 := .close 14 0x63916371634171303120329882a69654865492548254915442518541
private theorem box36640_6_gram22_checked : box36640_6_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram22_run (by decide +kernel)

def box36640_6_gram20 : Tree 11 := .split 19 0x938787a3a392312032103120321081a621a6a975759461949654965131207465a26586546154 4 5 (88597937329764) box36640_6_gram21 box36640_6_gram22
private theorem box36640_6_gram20_checked : box36640_6_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram20_run box36640_6_gram20_left_eq box36640_6_gram20_right_eq box36640_6_gram21_checked box36640_6_gram22_checked

def box36640_6_gram16 : Tree 11 := .split 4 0x7194746586549154 5 6 (76528064878369) box36640_6_gram17 box36640_6_gram20
private theorem box36640_6_gram16_checked : box36640_6_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram16_run box36640_6_gram16_left_eq box36640_6_gram16_right_eq box36640_6_gram17_checked box36640_6_gram20_checked

def box36640_6_gram12 : Tree 11 := .split 0 0x0 4 5 (76528064878369) box36640_6_gram13 box36640_6_gram16
private theorem box36640_6_gram12_checked : box36640_6_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram12_run box36640_6_gram12_left_eq box36640_6_gram12_right_eq box36640_6_gram13_checked box36640_6_gram16_checked

def box36640_6_gram8 : Tree 11 := .split 2 0x21949154 5 6 (52388319975579) box36640_6_gram9 box36640_6_gram12
private theorem box36640_6_gram8_checked : box36640_6_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram8_run box36640_6_gram8_left_eq box36640_6_gram8_right_eq box36640_6_gram9_checked box36640_6_gram12_checked

def box36640_6_gram2 : Tree 11 := .split 1 0xa265 4 5 (52388319975579) box36640_6_gram3 box36640_6_gram8
private theorem box36640_6_gram2_checked : box36640_6_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram2_run box36640_6_gram2_left_eq box36640_6_gram2_right_eq box36640_6_gram3_checked box36640_6_gram8_checked

private theorem box36640_6_gram23_run : box36640_6_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_6_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_6_gram1_right

private def box36640_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram1_right 0 0 4 5 (52388319975579) false).map Grid.toRows)
private def box36640_6_gram23_left : Option (Grid 11) := box36640_6_gram23_leftRows.map Grid.ofRows
private theorem box36640_6_gram23_left_eq : splitChild? row36640Orientation.signs box36640_6_gram1_right 0 0 4 5 (52388319975579) false = box36640_6_gram23_left := by decide +kernel

private def box36640_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram1_right 0 0 4 5 (52388319975579) true).map Grid.toRows)
private def box36640_6_gram23_right : Option (Grid 11) := box36640_6_gram23_rightRows.map Grid.ofRows
private theorem box36640_6_gram23_right_eq : splitChild? row36640Orientation.signs box36640_6_gram1_right 0 0 4 5 (52388319975579) true = box36640_6_gram23_right := by decide +kernel

private def box36640_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram23_left.bind (run row36640Orientation.signs 8 0x90418694965454913210925491545491405150213120321021949154))).map Grid.toRows)
private def box36640_6_gram24_run0 : Option (Grid 11) := box36640_6_gram24_run0Rows.map Grid.ofRows
private theorem box36640_6_gram24_run0_eq : (box36640_6_gram23_left.bind (run row36640Orientation.signs 8 0x90418694965454913210925491545491405150213120321021949154)) = box36640_6_gram24_run0 := by decide +kernel

private def box36640_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram24_run0.bind (run row36640Orientation.signs 6 0x904186949654549132109254))).map Grid.toRows)
private def box36640_6_gram24_run8 : Option (Grid 11) := box36640_6_gram24_run8Rows.map Grid.ofRows
private theorem box36640_6_gram24_run8_eq : (box36640_6_gram24_run0.bind (run row36640Orientation.signs 6 0x904186949654549132109254)) = box36640_6_gram24_run8 := by decide +kernel

private theorem box36640_6_gram24_run : box36640_6_gram23_left.bind (run row36640Orientation.signs 14 0x90418694965454913210925491545491405150213120321021949154) = box36640_6_gram24_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x90418694965454913210925491545491405150213120321021949154 box36640_6_gram24_run0_eq (box36640_6_gram24_run8_eq)

private def box36640_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram24_run8 0 0 5 6 (148947299586739) false).map Grid.toRows)
private def box36640_6_gram24_left : Option (Grid 11) := box36640_6_gram24_leftRows.map Grid.ofRows
private theorem box36640_6_gram24_left_eq : splitChild? row36640Orientation.signs box36640_6_gram24_run8 0 0 5 6 (148947299586739) false = box36640_6_gram24_left := by decide +kernel

private def box36640_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram24_run8 0 0 5 6 (148947299586739) true).map Grid.toRows)
private def box36640_6_gram24_right : Option (Grid 11) := box36640_6_gram24_rightRows.map Grid.ofRows
private theorem box36640_6_gram24_right_eq : splitChild? row36640Orientation.signs box36640_6_gram24_run8 0 0 5 6 (148947299586739) true = box36640_6_gram24_right := by decide +kernel

private def box36640_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram24_left.bind (run row36640Orientation.signs 8 0x823080928230938787a3a392809282307194905182a67465a2655061))).map Grid.toRows)
private def box36640_6_gram25_run0 : Option (Grid 11) := box36640_6_gram25_run0Rows.map Grid.ofRows
private theorem box36640_6_gram25_run0_eq : (box36640_6_gram24_left.bind (run row36640Orientation.signs 8 0x823080928230938787a3a392809282307194905182a67465a2655061)) = box36640_6_gram25_run0 := by decide +kernel

private def box36640_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram25_run0.bind (run row36640Orientation.signs 6 0x823080928230938787a3a392))).map Grid.toRows)
private def box36640_6_gram25_run8 : Option (Grid 11) := box36640_6_gram25_run8Rows.map Grid.ofRows
private theorem box36640_6_gram25_run8_eq : (box36640_6_gram25_run0.bind (run row36640Orientation.signs 6 0x823080928230938787a3a392)) = box36640_6_gram25_run8 := by decide +kernel

private theorem box36640_6_gram25_run : box36640_6_gram24_left.bind (run row36640Orientation.signs 14 0x823080928230938787a3a392809282307194905182a67465a2655061) = box36640_6_gram25_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x823080928230938787a3a392809282307194905182a67465a2655061 box36640_6_gram25_run0_eq (box36640_6_gram25_run8_eq)

private def box36640_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram25_run8 0 0 5 6 (124807554683949) false).map Grid.toRows)
private def box36640_6_gram25_left : Option (Grid 11) := box36640_6_gram25_leftRows.map Grid.ofRows
private theorem box36640_6_gram25_left_eq : splitChild? row36640Orientation.signs box36640_6_gram25_run8 0 0 5 6 (124807554683949) false = box36640_6_gram25_left := by decide +kernel

private def box36640_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram25_run8 0 0 5 6 (124807554683949) true).map Grid.toRows)
private def box36640_6_gram25_right : Option (Grid 11) := box36640_6_gram25_rightRows.map Grid.ofRows
private theorem box36640_6_gram25_right_eq : splitChild? row36640Orientation.signs box36640_6_gram25_run8 0 0 5 6 (124807554683949) true = box36640_6_gram25_right := by decide +kernel

private def box36640_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram25_left.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8938742a6a46587a3a392a952a452a0524051502182303120321082a6a2652165))).map Grid.toRows)
private def box36640_6_gram26_run0 : Option (Grid 11) := box36640_6_gram26_run0Rows.map Grid.ofRows
private theorem box36640_6_gram26_run0_eq : (box36640_6_gram25_left.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8938742a6a46587a3a392a952a452a0524051502182303120321082a6a2652165)) = box36640_6_gram26_run0 := by decide +kernel

private def box36640_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram26_run0.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8938742a6a46587a3a392a952a452a052))).map Grid.toRows)
private def box36640_6_gram26_run8 : Option (Grid 11) := box36640_6_gram26_run8Rows.map Grid.ofRows
private theorem box36640_6_gram26_run8_eq : (box36640_6_gram26_run0.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8938742a6a46587a3a392a952a452a052)) = box36640_6_gram26_run8 := by decide +kernel

private def box36640_6_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram26_run8.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8))).map Grid.toRows)
private def box36640_6_gram26_run16 : Option (Grid 11) := box36640_6_gram26_run16Rows.map Grid.ofRows
private theorem box36640_6_gram26_run16_eq : (box36640_6_gram26_run8.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8)) = box36640_6_gram26_run16 := by decide +kernel

private def box36640_6_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram26_run16.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793))).map Grid.toRows)
private def box36640_6_gram26_run24 : Option (Grid 11) := box36640_6_gram26_run24Rows.map Grid.ofRows
private theorem box36640_6_gram26_run24_eq : (box36640_6_gram26_run16.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793)) = box36640_6_gram26_run24 := by decide +kernel

private def box36640_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram26_run24.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a9))).map Grid.toRows)
private def box36640_6_gram26_run32 : Option (Grid 11) := box36640_6_gram26_run32Rows.map Grid.ofRows
private theorem box36640_6_gram26_run32_eq : (box36640_6_gram26_run24.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a9)) = box36640_6_gram26_run32 := by decide +kernel

private def box36640_6_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram26_run32.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952))).map Grid.toRows)
private def box36640_6_gram26_run40 : Option (Grid 11) := box36640_6_gram26_run40Rows.map Grid.ofRows
private theorem box36640_6_gram26_run40_eq : (box36640_6_gram26_run32.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952)) = box36640_6_gram26_run40 := by decide +kernel

private def box36640_6_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram26_run40.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6))).map Grid.toRows)
private def box36640_6_gram26_run48 : Option (Grid 11) := box36640_6_gram26_run48Rows.map Grid.ofRows
private theorem box36640_6_gram26_run48_eq : (box36640_6_gram26_run40.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6)) = box36640_6_gram26_run48 := by decide +kernel

private def box36640_6_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram26_run48.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a9429842))).map Grid.toRows)
private def box36640_6_gram26_run56 : Option (Grid 11) := box36640_6_gram26_run56Rows.map Grid.ofRows
private theorem box36640_6_gram26_run56_eq : (box36640_6_gram26_run48.bind (run row36640Orientation.signs 8 0xa210a09898a5a1959083a0928092a982a9429842)) = box36640_6_gram26_run56 := by decide +kernel

private def box36640_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram26_run56.bind (run row36640Orientation.signs 2 0xa210a098))).map Grid.toRows)
private def box36640_6_gram26_run64 : Option (Grid 11) := box36640_6_gram26_run64Rows.map Grid.ofRows
private theorem box36640_6_gram26_run64_eq : (box36640_6_gram26_run56.bind (run row36640Orientation.signs 2 0xa210a098)) = box36640_6_gram26_run64 := by decide +kernel

private theorem box36640_6_gram26_run : box36640_6_gram25_left.bind (run row36640Orientation.signs 66 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8938742a6a46587a3a392a952a452a0524051502182303120321082a6a2652165) = box36640_6_gram26_run64 :=
  run_from_eq row36640Orientation.signs 8 58 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8938742a6a46587a3a392a952a452a0524051502182303120321082a6a2652165 box36640_6_gram26_run0_eq (run_from_eq row36640Orientation.signs 8 50 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8938742a6a46587a3a392a952a452a052 box36640_6_gram26_run8_eq (run_from_eq row36640Orientation.signs 8 42 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8 box36640_6_gram26_run16_eq (run_from_eq row36640Orientation.signs 8 34 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793 box36640_6_gram26_run24_eq (run_from_eq row36640Orientation.signs 8 26 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a9 box36640_6_gram26_run32_eq (run_from_eq row36640Orientation.signs 8 18 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952 box36640_6_gram26_run40_eq (run_from_eq row36640Orientation.signs 8 10 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6 box36640_6_gram26_run48_eq (run_from_eq row36640Orientation.signs 8 2 0xa210a09898a5a1959083a0928092a982a9429842 box36640_6_gram26_run56_eq (box36640_6_gram26_run64_eq))))))))

def box36640_6_gram26 : Tree 11 := .close 66 0xa210a09898a5a1959083a0928092a982a94298428542934290a1829082a943a8938742a6a4658793a08390835492a3928092a952a942934290a19041a0218230321082a943a8a3879387a4652194925491548793a0835492a3928092a9429342904143a8938742a6a46587a3a392a952a452a0524051502182303120321082a6a2652165
private theorem box36640_6_gram26_checked : box36640_6_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram26_run (by decide +kernel)

private def box36640_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram25_right.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392a0928092a952a4529061905182a982a6a9757465a2659654a052605275615061))).map Grid.toRows)
private def box36640_6_gram27_run0 : Option (Grid 11) := box36640_6_gram27_run0Rows.map Grid.ofRows
private theorem box36640_6_gram27_run0_eq : (box36640_6_gram25_right.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392a0928092a952a4529061905182a982a6a9757465a2659654a052605275615061)) = box36640_6_gram27_run0 := by decide +kernel

private def box36640_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram27_run0.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392a0928092a952a4529061905182a982a6))).map Grid.toRows)
private def box36640_6_gram27_run8 : Option (Grid 11) := box36640_6_gram27_run8Rows.map Grid.ofRows
private theorem box36640_6_gram27_run8_eq : (box36640_6_gram27_run0.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392a0928092a952a4529061905182a982a6)) = box36640_6_gram27_run8 := by decide +kernel

private def box36640_6_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram27_run8.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392))).map Grid.toRows)
private def box36640_6_gram27_run16 : Option (Grid 11) := box36640_6_gram27_run16Rows.map Grid.ofRows
private theorem box36640_6_gram27_run16_eq : (box36640_6_gram27_run8.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392)) = box36640_6_gram27_run16 := by decide +kernel

private def box36640_6_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram27_run16.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a210))).map Grid.toRows)
private def box36640_6_gram27_run24 : Option (Grid 11) := box36640_6_gram27_run24Rows.map Grid.ofRows
private theorem box36640_6_gram27_run24_eq : (box36640_6_gram27_run16.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a210)) = box36640_6_gram27_run24 := by decide +kernel

private def box36640_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram27_run24.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273))).map Grid.toRows)
private def box36640_6_gram27_run32 : Option (Grid 11) := box36640_6_gram27_run32Rows.map Grid.ofRows
private theorem box36640_6_gram27_run32_eq : (box36640_6_gram27_run24.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273)) = box36640_6_gram27_run32 := by decide +kernel

private def box36640_6_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram27_run32.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a982854293428290))).map Grid.toRows)
private def box36640_6_gram27_run40 : Option (Grid 11) := box36640_6_gram27_run40Rows.map Grid.ofRows
private theorem box36640_6_gram27_run40_eq : (box36640_6_gram27_run32.bind (run row36640Orientation.signs 8 0xa254a4828290a210a195a985a0839083a3928092a982854293428290)) = box36640_6_gram27_run40 := by decide +kernel

private def box36640_6_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram27_run40.bind (run row36640Orientation.signs 6 0xa254a4828290a210a195a985))).map Grid.toRows)
private def box36640_6_gram27_run48 : Option (Grid 11) := box36640_6_gram27_run48Rows.map Grid.ofRows
private theorem box36640_6_gram27_run48_eq : (box36640_6_gram27_run40.bind (run row36640Orientation.signs 6 0xa254a4828290a210a195a985)) = box36640_6_gram27_run48 := by decide +kernel

private theorem box36640_6_gram27_run : box36640_6_gram25_right.bind (run row36640Orientation.signs 54 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392a0928092a952a4529061905182a982a6a9757465a2659654a052605275615061) = box36640_6_gram27_run48 :=
  run_from_eq row36640Orientation.signs 8 46 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392a0928092a952a4529061905182a982a6a9757465a2659654a052605275615061 box36640_6_gram27_run0_eq (run_from_eq row36640Orientation.signs 8 38 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392a0928092a952a4529061905182a982a6 box36640_6_gram27_run8_eq (run_from_eq row36640Orientation.signs 8 30 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392 box36640_6_gram27_run16_eq (run_from_eq row36640Orientation.signs 8 22 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a210 box36640_6_gram27_run24_eq (run_from_eq row36640Orientation.signs 8 14 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273 box36640_6_gram27_run32_eq (run_from_eq row36640Orientation.signs 8 6 0xa254a4828290a210a195a985a0839083a3928092a982854293428290 box36640_6_gram27_run40_eq (box36640_6_gram27_run48_eq))))))

def box36640_6_gram27 : Tree 11 := .close 54 0xa254a4828290a210a195a985a0839083a3928092a98285429342829043a8938785a682a6a975879390838273a3928092a4529342756186908230a21043a893877294719487a3a0839083a392a0928092a952a4529061905182a982a6a9757465a2659654a052605275615061
private theorem box36640_6_gram27_checked : box36640_6_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram27_run (by decide +kernel)

def box36640_6_gram25 : Tree 11 := .split 14 0x823080928230938787a3a392809282307194905182a67465a2655061 5 6 (124807554683949) box36640_6_gram26 box36640_6_gram27
private theorem box36640_6_gram25_checked : box36640_6_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram25_run box36640_6_gram25_left_eq box36640_6_gram25_right_eq box36640_6_gram26_checked box36640_6_gram27_checked

private def box36640_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram24_right.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a0839063a3716371a7617561a06131606320312093878096719487a3a392a0626052906132607465a26571655062965260525061))).map Grid.toRows)
private def box36640_6_gram28_run0 : Option (Grid 11) := box36640_6_gram28_run0Rows.map Grid.ofRows
private theorem box36640_6_gram28_run0_eq : (box36640_6_gram24_right.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a0839063a3716371a7617561a06131606320312093878096719487a3a392a0626052906132607465a26571655062965260525061)) = box36640_6_gram28_run0 := by decide +kernel

private def box36640_6_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram28_run0.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a0839063a3716371a7617561a06131606320312093878096719487a3a392a06260529061))).map Grid.toRows)
private def box36640_6_gram28_run8 : Option (Grid 11) := box36640_6_gram28_run8Rows.map Grid.ofRows
private theorem box36640_6_gram28_run8_eq : (box36640_6_gram28_run0.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a0839063a3716371a7617561a06131606320312093878096719487a3a392a06260529061)) = box36640_6_gram28_run8 := by decide +kernel

private def box36640_6_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram28_run8.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a0839063a3716371a7617561a061316063203120))).map Grid.toRows)
private def box36640_6_gram28_run16 : Option (Grid 11) := box36640_6_gram28_run16Rows.map Grid.ofRows
private theorem box36640_6_gram28_run16_eq : (box36640_6_gram28_run8.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a0839063a3716371a7617561a061316063203120)) = box36640_6_gram28_run16 := by decide +kernel

private def box36640_6_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram28_run16.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a0839063))).map Grid.toRows)
private def box36640_6_gram28_run24 : Option (Grid 11) := box36640_6_gram28_run24Rows.map Grid.ofRows
private theorem box36640_6_gram28_run24_eq : (box36640_6_gram28_run16.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a0839063)) = box36640_6_gram28_run24 := by decide +kernel

private theorem box36640_6_gram28_run : box36640_6_gram24_right.bind (run row36640Orientation.signs 32 0x21a02190213032963196a175a0839063a3716371a7617561a06131606320312093878096719487a3a392a0626052906132607465a26571655062965260525061) = box36640_6_gram28_run24 :=
  run_from_eq row36640Orientation.signs 8 24 0x21a02190213032963196a175a0839063a3716371a7617561a06131606320312093878096719487a3a392a0626052906132607465a26571655062965260525061 box36640_6_gram28_run0_eq (run_from_eq row36640Orientation.signs 8 16 0x21a02190213032963196a175a0839063a3716371a7617561a06131606320312093878096719487a3a392a06260529061 box36640_6_gram28_run8_eq (run_from_eq row36640Orientation.signs 8 8 0x21a02190213032963196a175a0839063a3716371a7617561a061316063203120 box36640_6_gram28_run16_eq (box36640_6_gram28_run24_eq)))

def box36640_6_gram28 : Tree 11 := .close 32 0x21a02190213032963196a175a0839063a3716371a7617561a06131606320312093878096719487a3a392a0626052906132607465a26571655062965260525061
private theorem box36640_6_gram28_checked : box36640_6_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram28_run (by decide +kernel)

def box36640_6_gram24 : Tree 11 := .split 14 0x90418694965454913210925491545491405150213120321021949154 5 6 (148947299586739) box36640_6_gram25 box36640_6_gram28
private theorem box36640_6_gram24_checked : box36640_6_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram24_run box36640_6_gram24_left_eq box36640_6_gram24_right_eq box36640_6_gram25_checked box36640_6_gram28_checked

private def box36640_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram23_right.bind (run row36640Orientation.signs 6 0x719431207465219491546542))).map Grid.toRows)
private def box36640_6_gram29_run0 : Option (Grid 11) := box36640_6_gram29_run0Rows.map Grid.ofRows
private theorem box36640_6_gram29_run0_eq : (box36640_6_gram23_right.bind (run row36640Orientation.signs 6 0x719431207465219491546542)) = box36640_6_gram29_run0 := by decide +kernel

private theorem box36640_6_gram29_run : box36640_6_gram23_right.bind (run row36640Orientation.signs 6 0x719431207465219491546542) = box36640_6_gram29_run0 :=
  box36640_6_gram29_run0_eq

private def box36640_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram29_run0 0 0 5 6 (145233471636692) false).map Grid.toRows)
private def box36640_6_gram29_left : Option (Grid 11) := box36640_6_gram29_leftRows.map Grid.ofRows
private theorem box36640_6_gram29_left_eq : splitChild? row36640Orientation.signs box36640_6_gram29_run0 0 0 5 6 (145233471636692) false = box36640_6_gram29_left := by decide +kernel

private def box36640_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram29_run0 0 0 5 6 (145233471636692) true).map Grid.toRows)
private def box36640_6_gram29_right : Option (Grid 11) := box36640_6_gram29_rightRows.map Grid.ofRows
private theorem box36640_6_gram29_right_eq : splitChild? row36640Orientation.signs box36640_6_gram29_run0 0 0 5 6 (145233471636692) true = box36640_6_gram29_right := by decide +kernel

private def box36640_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram29_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_6_gram30_run0 : Option (Grid 11) := box36640_6_gram30_run0Rows.map Grid.ofRows
private theorem box36640_6_gram30_run0_eq : (box36640_6_gram29_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_6_gram30_run0 := by decide +kernel

private theorem box36640_6_gram30_run : box36640_6_gram29_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_6_gram30_run0 :=
  box36640_6_gram30_run0_eq

private def box36640_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram30_run0 0 0 4 5 (76528064878369) false).map Grid.toRows)
private def box36640_6_gram30_left : Option (Grid 11) := box36640_6_gram30_leftRows.map Grid.ofRows
private theorem box36640_6_gram30_left_eq : splitChild? row36640Orientation.signs box36640_6_gram30_run0 0 0 4 5 (76528064878369) false = box36640_6_gram30_left := by decide +kernel

private def box36640_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram30_run0 0 0 4 5 (76528064878369) true).map Grid.toRows)
private def box36640_6_gram30_right : Option (Grid 11) := box36640_6_gram30_rightRows.map Grid.ofRows
private theorem box36640_6_gram30_right_eq : splitChild? row36640Orientation.signs box36640_6_gram30_run0 0 0 4 5 (76528064878369) true = box36640_6_gram30_right := by decide +kernel

private def box36640_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram30_left.bind (run row36640Orientation.signs 8 0x82733210938787a3a392312032107294719450213120321074659654865491542154))).map Grid.toRows)
private def box36640_6_gram31_run0 : Option (Grid 11) := box36640_6_gram31_run0Rows.map Grid.ofRows
private theorem box36640_6_gram31_run0_eq : (box36640_6_gram30_left.bind (run row36640Orientation.signs 8 0x82733210938787a3a392312032107294719450213120321074659654865491542154)) = box36640_6_gram31_run0 := by decide +kernel

private def box36640_6_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram31_run0.bind (run row36640Orientation.signs 8 0x82733210938787a3a3923120321072947194))).map Grid.toRows)
private def box36640_6_gram31_run8 : Option (Grid 11) := box36640_6_gram31_run8Rows.map Grid.ofRows
private theorem box36640_6_gram31_run8_eq : (box36640_6_gram31_run0.bind (run row36640Orientation.signs 8 0x82733210938787a3a3923120321072947194)) = box36640_6_gram31_run8 := by decide +kernel

private def box36640_6_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram31_run8.bind (run row36640Orientation.signs 1 0x8273))).map Grid.toRows)
private def box36640_6_gram31_run16 : Option (Grid 11) := box36640_6_gram31_run16Rows.map Grid.ofRows
private theorem box36640_6_gram31_run16_eq : (box36640_6_gram31_run8.bind (run row36640Orientation.signs 1 0x8273)) = box36640_6_gram31_run16 := by decide +kernel

private theorem box36640_6_gram31_run : box36640_6_gram30_left.bind (run row36640Orientation.signs 17 0x82733210938787a3a392312032107294719450213120321074659654865491542154) = box36640_6_gram31_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0x82733210938787a3a392312032107294719450213120321074659654865491542154 box36640_6_gram31_run0_eq (run_from_eq row36640Orientation.signs 8 1 0x82733210938787a3a3923120321072947194 box36640_6_gram31_run8_eq (box36640_6_gram31_run16_eq))

private def box36640_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram31_run16 0 0 5 6 (122950640708925) false).map Grid.toRows)
private def box36640_6_gram31_left : Option (Grid 11) := box36640_6_gram31_leftRows.map Grid.ofRows
private theorem box36640_6_gram31_left_eq : splitChild? row36640Orientation.signs box36640_6_gram31_run16 0 0 5 6 (122950640708925) false = box36640_6_gram31_left := by decide +kernel

private def box36640_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram31_run16 0 0 5 6 (122950640708925) true).map Grid.toRows)
private def box36640_6_gram31_right : Option (Grid 11) := box36640_6_gram31_rightRows.map Grid.ofRows
private theorem box36640_6_gram31_right_eq : splitChild? row36640Orientation.signs box36640_6_gram31_run16 0 0 5 6 (122950640708925) true = box36640_6_gram31_right := by decide +kernel

private def box36640_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram31_left.bind (run row36640Orientation.signs 8 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a8938742a6a46587a3a392a952a4526052506196514051502182a6a26521656154a052))).map Grid.toRows)
private def box36640_6_gram32_run0 : Option (Grid 11) := box36640_6_gram32_run0Rows.map Grid.ofRows
private theorem box36640_6_gram32_run0_eq : (box36640_6_gram31_left.bind (run row36640Orientation.signs 8 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a8938742a6a46587a3a392a952a4526052506196514051502182a6a26521656154a052)) = box36640_6_gram32_run0 := by decide +kernel

private def box36640_6_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram32_run0.bind (run row36640Orientation.signs 8 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a8938742a6a46587a3a392a952a45260525061))).map Grid.toRows)
private def box36640_6_gram32_run8 : Option (Grid 11) := box36640_6_gram32_run8Rows.map Grid.ofRows
private theorem box36640_6_gram32_run8_eq : (box36640_6_gram32_run0.bind (run row36640Orientation.signs 8 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a8938742a6a46587a3a392a952a45260525061)) = box36640_6_gram32_run8 := by decide +kernel

private def box36640_6_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram32_run8.bind (run row36640Orientation.signs 8 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a89387))).map Grid.toRows)
private def box36640_6_gram32_run16 : Option (Grid 11) := box36640_6_gram32_run16Rows.map Grid.ofRows
private theorem box36640_6_gram32_run16_eq : (box36640_6_gram32_run8.bind (run row36640Orientation.signs 8 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a89387)) = box36640_6_gram32_run16 := by decide +kernel

private def box36640_6_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram32_run16.bind (run row36640Orientation.signs 8 0xa482829090838092984282909073934270a1906143a8a0838092))).map Grid.toRows)
private def box36640_6_gram32_run24 : Option (Grid 11) := box36640_6_gram32_run24Rows.map Grid.ofRows
private theorem box36640_6_gram32_run24_eq : (box36640_6_gram32_run16.bind (run row36640Orientation.signs 8 0xa482829090838092984282909073934270a1906143a8a0838092)) = box36640_6_gram32_run24 := by decide +kernel

private def box36640_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram32_run24.bind (run row36640Orientation.signs 5 0xa4828290908380929842))).map Grid.toRows)
private def box36640_6_gram32_run32 : Option (Grid 11) := box36640_6_gram32_run32Rows.map Grid.ofRows
private theorem box36640_6_gram32_run32_eq : (box36640_6_gram32_run24.bind (run row36640Orientation.signs 5 0xa4828290908380929842)) = box36640_6_gram32_run32 := by decide +kernel

private theorem box36640_6_gram32_run : box36640_6_gram31_left.bind (run row36640Orientation.signs 37 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a8938742a6a46587a3a392a952a4526052506196514051502182a6a26521656154a052) = box36640_6_gram32_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a8938742a6a46587a3a392a952a4526052506196514051502182a6a26521656154a052 box36640_6_gram32_run0_eq (run_from_eq row36640Orientation.signs 8 21 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a8938742a6a46587a3a392a952a45260525061 box36640_6_gram32_run8_eq (run_from_eq row36640Orientation.signs 8 13 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a89387 box36640_6_gram32_run16_eq (run_from_eq row36640Orientation.signs 8 5 0xa482829090838092984282909073934270a1906143a8a0838092 box36640_6_gram32_run24_eq (box36640_6_gram32_run32_eq))))

def box36640_6_gram32 : Tree 11 := .close 37 0xa482829090838092984282909073934270a1906143a8a08380926052a342906150619051904143a8938742a6a46587a3a392a952a4526052506196514051502182a6a26521656154a052
private theorem box36640_6_gram32_checked : box36640_6_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram32_run (by decide +kernel)

private def box36640_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram31_right.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a45272a1a761a0619061905182a6a9757465a265716596548654a052605275615061))).map Grid.toRows)
private def box36640_6_gram33_run0 : Option (Grid 11) := box36640_6_gram33_run0Rows.map Grid.ofRows
private theorem box36640_6_gram33_run0_eq : (box36640_6_gram31_right.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a45272a1a761a0619061905182a6a9757465a265716596548654a052605275615061)) = box36640_6_gram33_run0 := by decide +kernel

private def box36640_6_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram33_run0.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a45272a1a761a0619061905182a6a9757465))).map Grid.toRows)
private def box36640_6_gram33_run8 : Option (Grid 11) := box36640_6_gram33_run8Rows.map Grid.ofRows
private theorem box36640_6_gram33_run8_eq : (box36640_6_gram33_run0.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a45272a1a761a0619061905182a6a9757465)) = box36640_6_gram33_run8 := by decide +kernel

private def box36640_6_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram33_run8.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a452))).map Grid.toRows)
private def box36640_6_gram33_run16 : Option (Grid 11) := box36640_6_gram33_run16Rows.map Grid.ofRows
private theorem box36640_6_gram33_run16_eq : (box36640_6_gram33_run8.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a452)) = box36640_6_gram33_run16 := by decide +kernel

private def box36640_6_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram33_run16.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3))).map Grid.toRows)
private def box36640_6_gram33_run24 : Option (Grid 11) := box36640_6_gram33_run24Rows.map Grid.ofRows
private theorem box36640_6_gram33_run24_eq : (box36640_6_gram33_run16.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3)) = box36640_6_gram33_run24 := by decide +kernel

private def box36640_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram33_run24.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342))).map Grid.toRows)
private def box36640_6_gram33_run32 : Option (Grid 11) := box36640_6_gram33_run32Rows.map Grid.ofRows
private theorem box36640_6_gram33_run32_eq : (box36640_6_gram33_run24.bind (run row36640Orientation.signs 8 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342)) = box36640_6_gram33_run32 := by decide +kernel

private def box36640_6_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram33_run32.bind (run row36640Orientation.signs 6 0xa120a195a0838073a392a982))).map Grid.toRows)
private def box36640_6_gram33_run40 : Option (Grid 11) := box36640_6_gram33_run40Rows.map Grid.ofRows
private theorem box36640_6_gram33_run40_eq : (box36640_6_gram33_run32.bind (run row36640Orientation.signs 6 0xa120a195a0838073a392a982)) = box36640_6_gram33_run40 := by decide +kernel

private theorem box36640_6_gram33_run : box36640_6_gram31_right.bind (run row36640Orientation.signs 46 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a45272a1a761a0619061905182a6a9757465a265716596548654a052605275615061) = box36640_6_gram33_run40 :=
  run_from_eq row36640Orientation.signs 8 38 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a45272a1a761a0619061905182a6a9757465a265716596548654a052605275615061 box36640_6_gram33_run0_eq (run_from_eq row36640Orientation.signs 8 30 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a45272a1a761a0619061905182a6a9757465 box36640_6_gram33_run8_eq (run_from_eq row36640Orientation.signs 8 22 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a452 box36640_6_gram33_run16_eq (run_from_eq row36640Orientation.signs 8 14 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3 box36640_6_gram33_run24_eq (run_from_eq row36640Orientation.signs 8 6 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342 box36640_6_gram33_run32_eq (box36640_6_gram33_run40_eq)))))

def box36640_6_gram33 : Tree 11 := .close 46 0xa120a195a0838073a392a982938270a1829082a6a08390838092a342a21043a89387a975a4757594719487a3a08390838273a39280929382a952a45272a1a761a0619061905182a6a9757465a265716596548654a052605275615061
private theorem box36640_6_gram33_checked : box36640_6_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram33_run (by decide +kernel)

def box36640_6_gram31 : Tree 11 := .split 17 0x82733210938787a3a392312032107294719450213120321074659654865491542154 5 6 (122950640708925) box36640_6_gram32 box36640_6_gram33
private theorem box36640_6_gram31_checked : box36640_6_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram31_run box36640_6_gram31_left_eq box36640_6_gram31_right_eq box36640_6_gram32_checked box36640_6_gram33_checked

private def box36640_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram30_right.bind (run row36640Orientation.signs 8 0x63a1938787a3a3929382312032103120321082a6a9757594a96185413120321081a67465719421949654865482549154))).map Grid.toRows)
private def box36640_6_gram34_run0 : Option (Grid 11) := box36640_6_gram34_run0Rows.map Grid.ofRows
private theorem box36640_6_gram34_run0_eq : (box36640_6_gram30_right.bind (run row36640Orientation.signs 8 0x63a1938787a3a3929382312032103120321082a6a9757594a96185413120321081a67465719421949654865482549154)) = box36640_6_gram34_run0 := by decide +kernel

private def box36640_6_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram34_run0.bind (run row36640Orientation.signs 8 0x63a1938787a3a3929382312032103120321082a6a9757594a961854131203210))).map Grid.toRows)
private def box36640_6_gram34_run8 : Option (Grid 11) := box36640_6_gram34_run8Rows.map Grid.ofRows
private theorem box36640_6_gram34_run8_eq : (box36640_6_gram34_run0.bind (run row36640Orientation.signs 8 0x63a1938787a3a3929382312032103120321082a6a9757594a961854131203210)) = box36640_6_gram34_run8 := by decide +kernel

private def box36640_6_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram34_run8.bind (run row36640Orientation.signs 8 0x63a1938787a3a3929382312032103120))).map Grid.toRows)
private def box36640_6_gram34_run16 : Option (Grid 11) := box36640_6_gram34_run16Rows.map Grid.ofRows
private theorem box36640_6_gram34_run16_eq : (box36640_6_gram34_run8.bind (run row36640Orientation.signs 8 0x63a1938787a3a3929382312032103120)) = box36640_6_gram34_run16 := by decide +kernel

private theorem box36640_6_gram34_run : box36640_6_gram30_right.bind (run row36640Orientation.signs 24 0x63a1938787a3a3929382312032103120321082a6a9757594a96185413120321081a67465719421949654865482549154) = box36640_6_gram34_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0x63a1938787a3a3929382312032103120321082a6a9757594a96185413120321081a67465719421949654865482549154 box36640_6_gram34_run0_eq (run_from_eq row36640Orientation.signs 8 8 0x63a1938787a3a3929382312032103120321082a6a9757594a961854131203210 box36640_6_gram34_run8_eq (box36640_6_gram34_run16_eq))

private def box36640_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram34_run16 0 0 5 6 (122950640708925) false).map Grid.toRows)
private def box36640_6_gram34_left : Option (Grid 11) := box36640_6_gram34_leftRows.map Grid.ofRows
private theorem box36640_6_gram34_left_eq : splitChild? row36640Orientation.signs box36640_6_gram34_run16 0 0 5 6 (122950640708925) false = box36640_6_gram34_left := by decide +kernel

private def box36640_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram34_run16 0 0 5 6 (122950640708925) true).map Grid.toRows)
private def box36640_6_gram34_right : Option (Grid 11) := box36640_6_gram34_rightRows.map Grid.ofRows
private theorem box36640_6_gram34_right_eq : splitChild? row36640Orientation.signs box36640_6_gram34_run16 0 0 5 6 (122950640708925) true = box36640_6_gram34_right := by decide +kernel

private def box36640_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram34_left.bind (run row36640Orientation.signs 8 0x93878793a39293825362938787938273938263a172a1a98571948273a39272a1a96185a682a6a265a1657165))).map Grid.toRows)
private def box36640_6_gram35_run0 : Option (Grid 11) := box36640_6_gram35_run0Rows.map Grid.ofRows
private theorem box36640_6_gram35_run0_eq : (box36640_6_gram34_left.bind (run row36640Orientation.signs 8 0x93878793a39293825362938787938273938263a172a1a98571948273a39272a1a96185a682a6a265a1657165)) = box36640_6_gram35_run0 := by decide +kernel

private def box36640_6_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram35_run0.bind (run row36640Orientation.signs 8 0x93878793a39293825362938787938273938263a172a1a98571948273))).map Grid.toRows)
private def box36640_6_gram35_run8 : Option (Grid 11) := box36640_6_gram35_run8Rows.map Grid.ofRows
private theorem box36640_6_gram35_run8_eq : (box36640_6_gram35_run0.bind (run row36640Orientation.signs 8 0x93878793a39293825362938787938273938263a172a1a98571948273)) = box36640_6_gram35_run8 := by decide +kernel

private def box36640_6_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram35_run8.bind (run row36640Orientation.signs 6 0x93878793a392938253629387))).map Grid.toRows)
private def box36640_6_gram35_run16 : Option (Grid 11) := box36640_6_gram35_run16Rows.map Grid.ofRows
private theorem box36640_6_gram35_run16_eq : (box36640_6_gram35_run8.bind (run row36640Orientation.signs 6 0x93878793a392938253629387)) = box36640_6_gram35_run16 := by decide +kernel

private theorem box36640_6_gram35_run : box36640_6_gram34_left.bind (run row36640Orientation.signs 22 0x93878793a39293825362938787938273938263a172a1a98571948273a39272a1a96185a682a6a265a1657165) = box36640_6_gram35_run16 :=
  run_from_eq row36640Orientation.signs 8 14 0x93878793a39293825362938787938273938263a172a1a98571948273a39272a1a96185a682a6a265a1657165 box36640_6_gram35_run0_eq (run_from_eq row36640Orientation.signs 8 6 0x93878793a39293825362938787938273938263a172a1a98571948273 box36640_6_gram35_run8_eq (box36640_6_gram35_run16_eq))

private def box36640_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram35_run16 0 0 4 5 (88597937329764) false).map Grid.toRows)
private def box36640_6_gram35_left : Option (Grid 11) := box36640_6_gram35_leftRows.map Grid.ofRows
private theorem box36640_6_gram35_left_eq : splitChild? row36640Orientation.signs box36640_6_gram35_run16 0 0 4 5 (88597937329764) false = box36640_6_gram35_left := by decide +kernel

private def box36640_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram35_run16 0 0 4 5 (88597937329764) true).map Grid.toRows)
private def box36640_6_gram35_right : Option (Grid 11) := box36640_6_gram35_rightRows.map Grid.ofRows
private theorem box36640_6_gram35_right_eq : splitChild? row36640Orientation.signs box36640_6_gram35_run16 0 0 4 5 (88597937329764) true = box36640_6_gram35_right := by decide +kernel

private def box36640_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram35_left.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a682a686a57465a165759471942194965486549254825491546154a45242518541))).map Grid.toRows)
private def box36640_6_gram36_run0 : Option (Grid 11) := box36640_6_gram36_run0Rows.map Grid.ofRows
private theorem box36640_6_gram36_run0_eq : (box36640_6_gram35_left.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a682a686a57465a165759471942194965486549254825491546154a45242518541)) = box36640_6_gram36_run0 := by decide +kernel

private def box36640_6_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram36_run0.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a682a686a57465a1657594719421949654))).map Grid.toRows)
private def box36640_6_gram36_run8 : Option (Grid 11) := box36640_6_gram36_run8Rows.map Grid.ofRows
private theorem box36640_6_gram36_run8_eq : (box36640_6_gram36_run0.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a682a686a57465a1657594719421949654)) = box36640_6_gram36_run8 := by decide +kernel

private def box36640_6_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram36_run8.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a6))).map Grid.toRows)
private def box36640_6_gram36_run16 : Option (Grid 11) := box36640_6_gram36_run16Rows.map Grid.ofRows
private theorem box36640_6_gram36_run16_eq : (box36640_6_gram36_run8.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a6)) = box36640_6_gram36_run16 := by decide +kernel

private def box36640_6_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram36_run16.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a575947194618463548154827387539382))).map Grid.toRows)
private def box36640_6_gram36_run24 : Option (Grid 11) := box36640_6_gram36_run24Rows.map Grid.ofRows
private theorem box36640_6_gram36_run24_eq : (box36640_6_gram36_run16.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a575947194618463548154827387539382)) = box36640_6_gram36_run24 := by decide +kernel

private def box36640_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram36_run24.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a5))).map Grid.toRows)
private def box36640_6_gram36_run32 : Option (Grid 11) := box36640_6_gram36_run32Rows.map Grid.ofRows
private theorem box36640_6_gram36_run32_eq : (box36640_6_gram36_run24.bind (run row36640Orientation.signs 8 0xa28585949854829385738273938253629832637131203210938785a6319686a5)) = box36640_6_gram36_run32 := by decide +kernel

private def box36640_6_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram36_run32.bind (run row36640Orientation.signs 8 0xa2858594985482938573827393825362))).map Grid.toRows)
private def box36640_6_gram36_run40 : Option (Grid 11) := box36640_6_gram36_run40Rows.map Grid.ofRows
private theorem box36640_6_gram36_run40_eq : (box36640_6_gram36_run32.bind (run row36640Orientation.signs 8 0xa2858594985482938573827393825362)) = box36640_6_gram36_run40 := by decide +kernel

private theorem box36640_6_gram36_run : box36640_6_gram35_left.bind (run row36640Orientation.signs 48 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a682a686a57465a165759471942194965486549254825491546154a45242518541) = box36640_6_gram36_run40 :=
  run_from_eq row36640Orientation.signs 8 40 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a682a686a57465a165759471942194965486549254825491546154a45242518541 box36640_6_gram36_run0_eq (run_from_eq row36640Orientation.signs 8 32 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a682a686a57465a1657594719421949654 box36640_6_gram36_run8_eq (run_from_eq row36640Orientation.signs 8 24 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a6 box36640_6_gram36_run16_eq (run_from_eq row36640Orientation.signs 8 16 0xa28585949854829385738273938253629832637131203210938785a6319686a575947194618463548154827387539382 box36640_6_gram36_run24_eq (run_from_eq row36640Orientation.signs 8 8 0xa28585949854829385738273938253629832637131203210938785a6319686a5 box36640_6_gram36_run32_eq (box36640_6_gram36_run40_eq)))))

def box36640_6_gram36 : Tree 11 := .close 48 0xa28585949854829385738273938253629832637131203210938785a6319686a57594719461846354815482738753938272a1965153413120321043a8539885a682a686a57465a165759471942194965486549254825491546154a45242518541
private theorem box36640_6_gram36_checked : box36640_6_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram36_run (by decide +kernel)

private def box36640_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram35_right.bind (run row36640Orientation.signs 8 0x9321213031203210329882a6319686a59654865463548254915442518541))).map Grid.toRows)
private def box36640_6_gram37_run0 : Option (Grid 11) := box36640_6_gram37_run0Rows.map Grid.ofRows
private theorem box36640_6_gram37_run0_eq : (box36640_6_gram35_right.bind (run row36640Orientation.signs 8 0x9321213031203210329882a6319686a59654865463548254915442518541)) = box36640_6_gram37_run0 := by decide +kernel

private def box36640_6_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram37_run0.bind (run row36640Orientation.signs 7 0x9321213031203210329882a63196))).map Grid.toRows)
private def box36640_6_gram37_run8 : Option (Grid 11) := box36640_6_gram37_run8Rows.map Grid.ofRows
private theorem box36640_6_gram37_run8_eq : (box36640_6_gram37_run0.bind (run row36640Orientation.signs 7 0x9321213031203210329882a63196)) = box36640_6_gram37_run8 := by decide +kernel

private theorem box36640_6_gram37_run : box36640_6_gram35_right.bind (run row36640Orientation.signs 15 0x9321213031203210329882a6319686a59654865463548254915442518541) = box36640_6_gram37_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x9321213031203210329882a6319686a59654865463548254915442518541 box36640_6_gram37_run0_eq (box36640_6_gram37_run8_eq)

def box36640_6_gram37 : Tree 11 := .close 15 0x9321213031203210329882a6319686a59654865463548254915442518541
private theorem box36640_6_gram37_checked : box36640_6_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram37_run (by decide +kernel)

def box36640_6_gram35 : Tree 11 := .split 22 0x93878793a39293825362938787938273938263a172a1a98571948273a39272a1a96185a682a6a265a1657165 4 5 (88597937329764) box36640_6_gram36 box36640_6_gram37
private theorem box36640_6_gram35_checked : box36640_6_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram35_run box36640_6_gram35_left_eq box36640_6_gram35_right_eq box36640_6_gram36_checked box36640_6_gram37_checked

private def box36640_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram34_right.bind (run row36640Orientation.signs 8 0x43a2a492a3924392a932a43232a1a3714371a9619361316063203210a38793873196a4757465a265716587649654865463545362605275615061))).map Grid.toRows)
private def box36640_6_gram38_run0 : Option (Grid 11) := box36640_6_gram38_run0Rows.map Grid.ofRows
private theorem box36640_6_gram38_run0_eq : (box36640_6_gram34_right.bind (run row36640Orientation.signs 8 0x43a2a492a3924392a932a43232a1a3714371a9619361316063203210a38793873196a4757465a265716587649654865463545362605275615061)) = box36640_6_gram38_run0 := by decide +kernel

private def box36640_6_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram38_run0.bind (run row36640Orientation.signs 8 0x43a2a492a3924392a932a43232a1a3714371a9619361316063203210a38793873196a4757465a2657165))).map Grid.toRows)
private def box36640_6_gram38_run8 : Option (Grid 11) := box36640_6_gram38_run8Rows.map Grid.ofRows
private theorem box36640_6_gram38_run8_eq : (box36640_6_gram38_run0.bind (run row36640Orientation.signs 8 0x43a2a492a3924392a932a43232a1a3714371a9619361316063203210a38793873196a4757465a2657165)) = box36640_6_gram38_run8 := by decide +kernel

private def box36640_6_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram38_run8.bind (run row36640Orientation.signs 8 0x43a2a492a3924392a932a43232a1a3714371a961936131606320))).map Grid.toRows)
private def box36640_6_gram38_run16 : Option (Grid 11) := box36640_6_gram38_run16Rows.map Grid.ofRows
private theorem box36640_6_gram38_run16_eq : (box36640_6_gram38_run8.bind (run row36640Orientation.signs 8 0x43a2a492a3924392a932a43232a1a3714371a961936131606320)) = box36640_6_gram38_run16 := by decide +kernel

private def box36640_6_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram38_run16.bind (run row36640Orientation.signs 5 0x43a2a492a3924392a932))).map Grid.toRows)
private def box36640_6_gram38_run24 : Option (Grid 11) := box36640_6_gram38_run24Rows.map Grid.ofRows
private theorem box36640_6_gram38_run24_eq : (box36640_6_gram38_run16.bind (run row36640Orientation.signs 5 0x43a2a492a3924392a932)) = box36640_6_gram38_run24 := by decide +kernel

private theorem box36640_6_gram38_run : box36640_6_gram34_right.bind (run row36640Orientation.signs 29 0x43a2a492a3924392a932a43232a1a3714371a9619361316063203210a38793873196a4757465a265716587649654865463545362605275615061) = box36640_6_gram38_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0x43a2a492a3924392a932a43232a1a3714371a9619361316063203210a38793873196a4757465a265716587649654865463545362605275615061 box36640_6_gram38_run0_eq (run_from_eq row36640Orientation.signs 8 13 0x43a2a492a3924392a932a43232a1a3714371a9619361316063203210a38793873196a4757465a2657165 box36640_6_gram38_run8_eq (run_from_eq row36640Orientation.signs 8 5 0x43a2a492a3924392a932a43232a1a3714371a961936131606320 box36640_6_gram38_run16_eq (box36640_6_gram38_run24_eq)))

def box36640_6_gram38 : Tree 11 := .close 29 0x43a2a492a3924392a932a43232a1a3714371a9619361316063203210a38793873196a4757465a265716587649654865463545362605275615061
private theorem box36640_6_gram38_checked : box36640_6_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram38_run (by decide +kernel)

def box36640_6_gram34 : Tree 11 := .split 24 0x63a1938787a3a3929382312032103120321082a6a9757594a96185413120321081a67465719421949654865482549154 5 6 (122950640708925) box36640_6_gram35 box36640_6_gram38
private theorem box36640_6_gram34_checked : box36640_6_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram34_run box36640_6_gram34_left_eq box36640_6_gram34_right_eq box36640_6_gram35_checked box36640_6_gram38_checked

def box36640_6_gram30 : Tree 11 := .split 1 0xa265 4 5 (76528064878369) box36640_6_gram31 box36640_6_gram34
private theorem box36640_6_gram30_checked : box36640_6_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram30_run box36640_6_gram30_left_eq box36640_6_gram30_right_eq box36640_6_gram31_checked box36640_6_gram34_checked

private def box36640_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram29_right.bind (run row36640Orientation.signs 8 0x756465a375835463536263a132a1a3716371a761316063203210539885a731a7a3879387a1757594719487646052a7617465a26571658654506260525061))).map Grid.toRows)
private def box36640_6_gram39_run0 : Option (Grid 11) := box36640_6_gram39_run0Rows.map Grid.ofRows
private theorem box36640_6_gram39_run0_eq : (box36640_6_gram29_right.bind (run row36640Orientation.signs 8 0x756465a375835463536263a132a1a3716371a761316063203210539885a731a7a3879387a1757594719487646052a7617465a26571658654506260525061)) = box36640_6_gram39_run0 := by decide +kernel

private def box36640_6_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram39_run0.bind (run row36640Orientation.signs 8 0x756465a375835463536263a132a1a3716371a761316063203210539885a731a7a3879387a1757594719487646052))).map Grid.toRows)
private def box36640_6_gram39_run8 : Option (Grid 11) := box36640_6_gram39_run8Rows.map Grid.ofRows
private theorem box36640_6_gram39_run8_eq : (box36640_6_gram39_run0.bind (run row36640Orientation.signs 8 0x756465a375835463536263a132a1a3716371a761316063203210539885a731a7a3879387a1757594719487646052)) = box36640_6_gram39_run8 := by decide +kernel

private def box36640_6_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram39_run8.bind (run row36640Orientation.signs 8 0x756465a375835463536263a132a1a3716371a761316063203210539885a7))).map Grid.toRows)
private def box36640_6_gram39_run16 : Option (Grid 11) := box36640_6_gram39_run16Rows.map Grid.ofRows
private theorem box36640_6_gram39_run16_eq : (box36640_6_gram39_run8.bind (run row36640Orientation.signs 8 0x756465a375835463536263a132a1a3716371a761316063203210539885a7)) = box36640_6_gram39_run16 := by decide +kernel

private def box36640_6_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram39_run16.bind (run row36640Orientation.signs 7 0x756465a375835463536263a132a1))).map Grid.toRows)
private def box36640_6_gram39_run24 : Option (Grid 11) := box36640_6_gram39_run24Rows.map Grid.ofRows
private theorem box36640_6_gram39_run24_eq : (box36640_6_gram39_run16.bind (run row36640Orientation.signs 7 0x756465a375835463536263a132a1)) = box36640_6_gram39_run24 := by decide +kernel

private theorem box36640_6_gram39_run : box36640_6_gram29_right.bind (run row36640Orientation.signs 31 0x756465a375835463536263a132a1a3716371a761316063203210539885a731a7a3879387a1757594719487646052a7617465a26571658654506260525061) = box36640_6_gram39_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0x756465a375835463536263a132a1a3716371a761316063203210539885a731a7a3879387a1757594719487646052a7617465a26571658654506260525061 box36640_6_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 15 0x756465a375835463536263a132a1a3716371a761316063203210539885a731a7a3879387a1757594719487646052 box36640_6_gram39_run8_eq (run_from_eq row36640Orientation.signs 8 7 0x756465a375835463536263a132a1a3716371a761316063203210539885a7 box36640_6_gram39_run16_eq (box36640_6_gram39_run24_eq)))

def box36640_6_gram39 : Tree 11 := .close 31 0x756465a375835463536263a132a1a3716371a761316063203210539885a731a7a3879387a1757594719487646052a7617465a26571658654506260525061
private theorem box36640_6_gram39_checked : box36640_6_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram39_run (by decide +kernel)

def box36640_6_gram29 : Tree 11 := .split 6 0x719431207465219491546542 5 6 (145233471636692) box36640_6_gram30 box36640_6_gram39
private theorem box36640_6_gram29_checked : box36640_6_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram29_run box36640_6_gram29_left_eq box36640_6_gram29_right_eq box36640_6_gram30_checked box36640_6_gram39_checked

def box36640_6_gram23 : Tree 11 := .split 0 0x0 4 5 (52388319975579) box36640_6_gram24 box36640_6_gram29
private theorem box36640_6_gram23_checked : box36640_6_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram23_run box36640_6_gram23_left_eq box36640_6_gram23_right_eq box36640_6_gram24_checked box36640_6_gram29_checked

def box36640_6_gram1 : Tree 11 := .split 0 0x0 5 6 (100667809781159) box36640_6_gram2 box36640_6_gram23
private theorem box36640_6_gram1_checked : box36640_6_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram1_run box36640_6_gram1_left_eq box36640_6_gram1_right_eq box36640_6_gram2_checked box36640_6_gram23_checked

private def box36640_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram0_right.bind (run row36640Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36640_6_gram40_run0 : Option (Grid 11) := box36640_6_gram40_run0Rows.map Grid.ofRows
private theorem box36640_6_gram40_run0_eq : (box36640_6_gram0_right.bind (run row36640Orientation.signs 1 0x6542)) = box36640_6_gram40_run0 := by decide +kernel

private theorem box36640_6_gram40_run : box36640_6_gram0_right.bind (run row36640Orientation.signs 1 0x6542) = box36640_6_gram40_run0 :=
  box36640_6_gram40_run0_eq

private def box36640_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram40_run0 0 0 5 6 (78483434744653) false).map Grid.toRows)
private def box36640_6_gram40_left : Option (Grid 11) := box36640_6_gram40_leftRows.map Grid.ofRows
private theorem box36640_6_gram40_left_eq : splitChild? row36640Orientation.signs box36640_6_gram40_run0 0 0 5 6 (78483434744653) false = box36640_6_gram40_left := by decide +kernel

private def box36640_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram40_run0 0 0 5 6 (78483434744653) true).map Grid.toRows)
private def box36640_6_gram40_right : Option (Grid 11) := box36640_6_gram40_rightRows.map Grid.ofRows
private theorem box36640_6_gram40_right_eq : splitChild? row36640Orientation.signs box36640_6_gram40_run0 0 0 5 6 (78483434744653) true = box36640_6_gram40_right := by decide +kernel

private def box36640_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram40_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265))).map Grid.toRows)
private def box36640_6_gram41_run0 : Option (Grid 11) := box36640_6_gram41_run0Rows.map Grid.ofRows
private theorem box36640_6_gram41_run0_eq : (box36640_6_gram40_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265)) = box36640_6_gram41_run0 := by decide +kernel

private theorem box36640_6_gram41_run : box36640_6_gram40_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265) = box36640_6_gram41_run0 :=
  box36640_6_gram41_run0_eq

private def box36640_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram41_run0 0 0 4 5 (148947299586739) false).map Grid.toRows)
private def box36640_6_gram41_left : Option (Grid 11) := box36640_6_gram41_leftRows.map Grid.ofRows
private theorem box36640_6_gram41_left_eq : splitChild? row36640Orientation.signs box36640_6_gram41_run0 0 0 4 5 (148947299586739) false = box36640_6_gram41_left := by decide +kernel

private def box36640_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram41_run0 0 0 4 5 (148947299586739) true).map Grid.toRows)
private def box36640_6_gram41_right : Option (Grid 11) := box36640_6_gram41_rightRows.map Grid.ofRows
private theorem box36640_6_gram41_right_eq : splitChild? row36640Orientation.signs box36640_6_gram41_run0 0 0 4 5 (148947299586739) true = box36640_6_gram41_right := by decide +kernel

private theorem box36640_6_gram42_run : box36640_6_gram41_left.bind (run row36640Orientation.signs 0 0x0) = box36640_6_gram41_left :=
  run_from_zero row36640Orientation.signs 0 box36640_6_gram41_left

private def box36640_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram41_left 0 0 5 6 (41296132457326) false).map Grid.toRows)
private def box36640_6_gram42_left : Option (Grid 11) := box36640_6_gram42_leftRows.map Grid.ofRows
private theorem box36640_6_gram42_left_eq : splitChild? row36640Orientation.signs box36640_6_gram41_left 0 0 5 6 (41296132457326) false = box36640_6_gram42_left := by decide +kernel

private def box36640_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram41_left 0 0 5 6 (41296132457326) true).map Grid.toRows)
private def box36640_6_gram42_right : Option (Grid 11) := box36640_6_gram42_rightRows.map Grid.ofRows
private theorem box36640_6_gram42_right_eq : splitChild? row36640Orientation.signs box36640_6_gram41_left 0 0 5 6 (41296132457326) true = box36640_6_gram42_right := by decide +kernel

private def box36640_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram42_left.bind (run row36640Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box36640_6_gram43_run0 : Option (Grid 11) := box36640_6_gram43_run0Rows.map Grid.ofRows
private theorem box36640_6_gram43_run0_eq : (box36640_6_gram42_left.bind (run row36640Orientation.signs 3 0xa26565a2a265)) = box36640_6_gram43_run0 := by decide +kernel

private theorem box36640_6_gram43_run : box36640_6_gram42_left.bind (run row36640Orientation.signs 3 0xa26565a2a265) = box36640_6_gram43_run0 :=
  box36640_6_gram43_run0_eq

def box36640_6_gram43 : Tree 11 := .close 3 0xa26565a2a265
private theorem box36640_6_gram43_checked : box36640_6_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram43_run (by decide +kernel)

private def box36640_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram42_right.bind (run row36640Orientation.signs 4 0x31203210a2652165))).map Grid.toRows)
private def box36640_6_gram44_run0 : Option (Grid 11) := box36640_6_gram44_run0Rows.map Grid.ofRows
private theorem box36640_6_gram44_run0_eq : (box36640_6_gram42_right.bind (run row36640Orientation.signs 4 0x31203210a2652165)) = box36640_6_gram44_run0 := by decide +kernel

private theorem box36640_6_gram44_run : box36640_6_gram42_right.bind (run row36640Orientation.signs 4 0x31203210a2652165) = box36640_6_gram44_run0 :=
  box36640_6_gram44_run0_eq

private def box36640_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram44_run0 0 0 4 5 (124807554683949) false).map Grid.toRows)
private def box36640_6_gram44_left : Option (Grid 11) := box36640_6_gram44_leftRows.map Grid.ofRows
private theorem box36640_6_gram44_left_eq : splitChild? row36640Orientation.signs box36640_6_gram44_run0 0 0 4 5 (124807554683949) false = box36640_6_gram44_left := by decide +kernel

private def box36640_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram44_run0 0 0 4 5 (124807554683949) true).map Grid.toRows)
private def box36640_6_gram44_right : Option (Grid 11) := box36640_6_gram44_rightRows.map Grid.ofRows
private theorem box36640_6_gram44_right_eq : splitChild? row36640Orientation.signs box36640_6_gram44_run0 0 0 4 5 (124807554683949) true = box36640_6_gram44_right := by decide +kernel

private def box36640_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram44_left.bind (run row36640Orientation.signs 5 0x71949051865491545042))).map Grid.toRows)
private def box36640_6_gram45_run0 : Option (Grid 11) := box36640_6_gram45_run0Rows.map Grid.ofRows
private theorem box36640_6_gram45_run0_eq : (box36640_6_gram44_left.bind (run row36640Orientation.signs 5 0x71949051865491545042)) = box36640_6_gram45_run0 := by decide +kernel

private theorem box36640_6_gram45_run : box36640_6_gram44_left.bind (run row36640Orientation.signs 5 0x71949051865491545042) = box36640_6_gram45_run0 :=
  box36640_6_gram45_run0_eq

private def box36640_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram45_run0 0 0 5 6 (59889783600989) false).map Grid.toRows)
private def box36640_6_gram45_left : Option (Grid 11) := box36640_6_gram45_leftRows.map Grid.ofRows
private theorem box36640_6_gram45_left_eq : splitChild? row36640Orientation.signs box36640_6_gram45_run0 0 0 5 6 (59889783600989) false = box36640_6_gram45_left := by decide +kernel

private def box36640_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram45_run0 0 0 5 6 (59889783600989) true).map Grid.toRows)
private def box36640_6_gram45_right : Option (Grid 11) := box36640_6_gram45_rightRows.map Grid.ofRows
private theorem box36640_6_gram45_right_eq : splitChild? row36640Orientation.signs box36640_6_gram45_run0 0 0 5 6 (59889783600989) true = box36640_6_gram45_right := by decide +kernel

private def box36640_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram45_left.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a3719651405150213120321071a981a6a965a2654265a16571652165619496549651))).map Grid.toRows)
private def box36640_6_gram46_run0 : Option (Grid 11) := box36640_6_gram46_run0Rows.map Grid.ofRows
private theorem box36640_6_gram46_run0_eq : (box36640_6_gram45_left.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a3719651405150213120321071a981a6a965a2654265a16571652165619496549651)) = box36640_6_gram46_run0 := by decide +kernel

private def box36640_6_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram46_run0.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a3719651405150213120321071a981a6a965))).map Grid.toRows)
private def box36640_6_gram46_run8 : Option (Grid 11) := box36640_6_gram46_run8Rows.map Grid.ofRows
private theorem box36640_6_gram46_run8_eq : (box36640_6_gram46_run0.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a3719651405150213120321071a981a6a965)) = box36640_6_gram46_run8 := by decide +kernel

private def box36640_6_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram46_run8.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a371))).map Grid.toRows)
private def box36640_6_gram46_run16 : Option (Grid 11) := box36640_6_gram46_run16Rows.map Grid.ofRows
private theorem box36640_6_gram46_run16_eq : (box36640_6_gram46_run8.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a371)) = box36640_6_gram46_run16 := by decide +kernel

private def box36640_6_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram46_run16.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465))).map Grid.toRows)
private def box36640_6_gram46_run24 : Option (Grid 11) := box36640_6_gram46_run24Rows.map Grid.ofRows
private theorem box36640_6_gram46_run24_eq : (box36640_6_gram46_run16.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465)) = box36640_6_gram46_run24 := by decide +kernel

private def box36640_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram46_run24.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a165))).map Grid.toRows)
private def box36640_6_gram46_run32 : Option (Grid 11) := box36640_6_gram46_run32Rows.map Grid.ofRows
private theorem box36640_6_gram46_run32_eq : (box36640_6_gram46_run24.bind (run row36640Orientation.signs 8 0x92109073934290a170a1324043a89387a165)) = box36640_6_gram46_run32 := by decide +kernel

private def box36640_6_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram46_run32.bind (run row36640Orientation.signs 1 0x9210))).map Grid.toRows)
private def box36640_6_gram46_run40 : Option (Grid 11) := box36640_6_gram46_run40Rows.map Grid.ofRows
private theorem box36640_6_gram46_run40_eq : (box36640_6_gram46_run32.bind (run row36640Orientation.signs 1 0x9210)) = box36640_6_gram46_run40 := by decide +kernel

private theorem box36640_6_gram46_run : box36640_6_gram45_left.bind (run row36640Orientation.signs 41 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a3719651405150213120321071a981a6a965a2654265a16571652165619496549651) = box36640_6_gram46_run40 :=
  run_from_eq row36640Orientation.signs 8 33 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a3719651405150213120321071a981a6a965a2654265a16571652165619496549651 box36640_6_gram46_run0_eq (run_from_eq row36640Orientation.signs 8 25 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a3719651405150213120321071a981a6a965 box36640_6_gram46_run8_eq (run_from_eq row36640Orientation.signs 8 17 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a371 box36640_6_gram46_run16_eq (run_from_eq row36640Orientation.signs 8 9 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465 box36640_6_gram46_run24_eq (run_from_eq row36640Orientation.signs 8 1 0x92109073934290a170a1324043a89387a165 box36640_6_gram46_run32_eq (box36640_6_gram46_run40_eq)))))

def box36640_6_gram46 : Tree 11 := .close 41 0x92109073934290a170a1324043a89387a1659254a37140513120321042a67196a465619487a37183a062a45260525042a3719651405150213120321071a981a6a965a2654265a16571652165619496549651
private theorem box36640_6_gram46_checked : box36640_6_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram46_run (by decide +kernel)

private def box36640_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram45_right.bind (run row36640Orientation.signs 8 0x3210938787a3a371719481a67465a26542657165216586549651))).map Grid.toRows)
private def box36640_6_gram47_run0 : Option (Grid 11) := box36640_6_gram47_run0Rows.map Grid.ofRows
private theorem box36640_6_gram47_run0_eq : (box36640_6_gram45_right.bind (run row36640Orientation.signs 8 0x3210938787a3a371719481a67465a26542657165216586549651)) = box36640_6_gram47_run0 := by decide +kernel

private def box36640_6_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram47_run0.bind (run row36640Orientation.signs 5 0x3210938787a3a3717194))).map Grid.toRows)
private def box36640_6_gram47_run8 : Option (Grid 11) := box36640_6_gram47_run8Rows.map Grid.ofRows
private theorem box36640_6_gram47_run8_eq : (box36640_6_gram47_run0.bind (run row36640Orientation.signs 5 0x3210938787a3a3717194)) = box36640_6_gram47_run8 := by decide +kernel

private theorem box36640_6_gram47_run : box36640_6_gram45_right.bind (run row36640Orientation.signs 13 0x3210938787a3a371719481a67465a26542657165216586549651) = box36640_6_gram47_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x3210938787a3a371719481a67465a26542657165216586549651 box36640_6_gram47_run0_eq (box36640_6_gram47_run8_eq)

private def box36640_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram47_run8 0 0 4 5 (112737682232554) false).map Grid.toRows)
private def box36640_6_gram47_left : Option (Grid 11) := box36640_6_gram47_leftRows.map Grid.ofRows
private theorem box36640_6_gram47_left_eq : splitChild? row36640Orientation.signs box36640_6_gram47_run8 0 0 4 5 (112737682232554) false = box36640_6_gram47_left := by decide +kernel

private def box36640_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram47_run8 0 0 4 5 (112737682232554) true).map Grid.toRows)
private def box36640_6_gram47_right : Option (Grid 11) := box36640_6_gram47_rightRows.map Grid.ofRows
private theorem box36640_6_gram47_right_eq : splitChild? row36640Orientation.signs box36640_6_gram47_run8 0 0 4 5 (112737682232554) true = box36640_6_gram47_right := by decide +kernel

private def box36640_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram47_left.bind (run row36640Orientation.signs 8 0x932121303120321031a9a398329882a6a965a16521656194986496548654925491548541))).map Grid.toRows)
private def box36640_6_gram48_run0 : Option (Grid 11) := box36640_6_gram48_run0Rows.map Grid.ofRows
private theorem box36640_6_gram48_run0_eq : (box36640_6_gram47_left.bind (run row36640Orientation.signs 8 0x932121303120321031a9a398329882a6a965a16521656194986496548654925491548541)) = box36640_6_gram48_run0 := by decide +kernel

private def box36640_6_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram48_run0.bind (run row36640Orientation.signs 8 0x932121303120321031a9a398329882a6a965a165))).map Grid.toRows)
private def box36640_6_gram48_run8 : Option (Grid 11) := box36640_6_gram48_run8Rows.map Grid.ofRows
private theorem box36640_6_gram48_run8_eq : (box36640_6_gram48_run0.bind (run row36640Orientation.signs 8 0x932121303120321031a9a398329882a6a965a165)) = box36640_6_gram48_run8 := by decide +kernel

private def box36640_6_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram48_run8.bind (run row36640Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box36640_6_gram48_run16 : Option (Grid 11) := box36640_6_gram48_run16Rows.map Grid.ofRows
private theorem box36640_6_gram48_run16_eq : (box36640_6_gram48_run8.bind (run row36640Orientation.signs 2 0x93212130)) = box36640_6_gram48_run16 := by decide +kernel

private theorem box36640_6_gram48_run : box36640_6_gram47_left.bind (run row36640Orientation.signs 18 0x932121303120321031a9a398329882a6a965a16521656194986496548654925491548541) = box36640_6_gram48_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x932121303120321031a9a398329882a6a965a16521656194986496548654925491548541 box36640_6_gram48_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x932121303120321031a9a398329882a6a965a165 box36640_6_gram48_run8_eq (box36640_6_gram48_run16_eq))

def box36640_6_gram48 : Tree 11 := .close 18 0x932121303120321031a9a398329882a6a965a16521656194986496548654925491548541
private theorem box36640_6_gram48_checked : box36640_6_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram48_run (by decide +kernel)

private def box36640_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram47_right.bind (run row36640Orientation.signs 8 0x923193213120329882a62165619498649654865492548254915442518541))).map Grid.toRows)
private def box36640_6_gram49_run0 : Option (Grid 11) := box36640_6_gram49_run0Rows.map Grid.ofRows
private theorem box36640_6_gram49_run0_eq : (box36640_6_gram47_right.bind (run row36640Orientation.signs 8 0x923193213120329882a62165619498649654865492548254915442518541)) = box36640_6_gram49_run0 := by decide +kernel

private def box36640_6_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram49_run0.bind (run row36640Orientation.signs 7 0x923193213120329882a621656194))).map Grid.toRows)
private def box36640_6_gram49_run8 : Option (Grid 11) := box36640_6_gram49_run8Rows.map Grid.ofRows
private theorem box36640_6_gram49_run8_eq : (box36640_6_gram49_run0.bind (run row36640Orientation.signs 7 0x923193213120329882a621656194)) = box36640_6_gram49_run8 := by decide +kernel

private theorem box36640_6_gram49_run : box36640_6_gram47_right.bind (run row36640Orientation.signs 15 0x923193213120329882a62165619498649654865492548254915442518541) = box36640_6_gram49_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x923193213120329882a62165619498649654865492548254915442518541 box36640_6_gram49_run0_eq (box36640_6_gram49_run8_eq)

def box36640_6_gram49 : Tree 11 := .close 15 0x923193213120329882a62165619498649654865492548254915442518541
private theorem box36640_6_gram49_checked : box36640_6_gram49.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram49_run (by decide +kernel)

def box36640_6_gram47 : Tree 11 := .split 13 0x3210938787a3a371719481a67465a26542657165216586549651 4 5 (112737682232554) box36640_6_gram48 box36640_6_gram49
private theorem box36640_6_gram47_checked : box36640_6_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram47_run box36640_6_gram47_left_eq box36640_6_gram47_right_eq box36640_6_gram48_checked box36640_6_gram49_checked

def box36640_6_gram45 : Tree 11 := .split 5 0x71949051865491545042 5 6 (59889783600989) box36640_6_gram46 box36640_6_gram47
private theorem box36640_6_gram45_checked : box36640_6_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram45_run box36640_6_gram45_left_eq box36640_6_gram45_right_eq box36640_6_gram46_checked box36640_6_gram47_checked

private def box36640_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram44_right.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a9859685759471947183984285429042a9519051405182a681a674659654865482549154a0525042))).map Grid.toRows)
private def box36640_6_gram50_run0 : Option (Grid 11) := box36640_6_gram50_run0Rows.map Grid.ofRows
private theorem box36640_6_gram50_run0_eq : (box36640_6_gram44_right.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a9859685759471947183984285429042a9519051405182a681a674659654865482549154a0525042)) = box36640_6_gram50_run0 := by decide +kernel

private def box36640_6_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram50_run0.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a9859685759471947183984285429042a9519051405182a6))).map Grid.toRows)
private def box36640_6_gram50_run8 : Option (Grid 11) := box36640_6_gram50_run8Rows.map Grid.ofRows
private theorem box36640_6_gram50_run8_eq : (box36640_6_gram50_run0.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a9859685759471947183984285429042a9519051405182a6)) = box36640_6_gram50_run8 := by decide +kernel

private def box36640_6_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram50_run8.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a985968575947194))).map Grid.toRows)
private def box36640_6_gram50_run16 : Option (Grid 11) := box36640_6_gram50_run16Rows.map Grid.ofRows
private theorem box36640_6_gram50_run16_eq : (box36640_6_gram50_run8.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a985968575947194)) = box36640_6_gram50_run16 := by decide +kernel

private def box36640_6_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram50_run16.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a3713120))).map Grid.toRows)
private def box36640_6_gram50_run24 : Option (Grid 11) := box36640_6_gram50_run24Rows.map Grid.ofRows
private theorem box36640_6_gram50_run24_eq : (box36640_6_gram50_run16.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a3713120)) = box36640_6_gram50_run24 := by decide +kernel

private def box36640_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram50_run24.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341))).map Grid.toRows)
private def box36640_6_gram50_run32 : Option (Grid 11) := box36640_6_gram50_run32Rows.map Grid.ofRows
private theorem box36640_6_gram50_run32_eq : (box36640_6_gram50_run24.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341)) = box36640_6_gram50_run32 := by decide +kernel

private def box36640_6_gram50_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram50_run32.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398))).map Grid.toRows)
private def box36640_6_gram50_run40 : Option (Grid 11) := box36640_6_gram50_run40Rows.map Grid.ofRows
private theorem box36640_6_gram50_run40_eq : (box36640_6_gram50_run32.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398)) = box36640_6_gram50_run40 := by decide +kernel

private def box36640_6_gram50_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram50_run40.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a83298))).map Grid.toRows)
private def box36640_6_gram50_run48 : Option (Grid 11) := box36640_6_gram50_run48Rows.map Grid.ofRows
private theorem box36640_6_gram50_run48_eq : (box36640_6_gram50_run40.bind (run row36640Orientation.signs 8 0x9321329021909210907370a19361312063a83298)) = box36640_6_gram50_run48 := by decide +kernel

private def box36640_6_gram50_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram50_run48.bind (run row36640Orientation.signs 2 0x93213290))).map Grid.toRows)
private def box36640_6_gram50_run56 : Option (Grid 11) := box36640_6_gram50_run56Rows.map Grid.ofRows
private theorem box36640_6_gram50_run56_eq : (box36640_6_gram50_run48.bind (run row36640Orientation.signs 2 0x93213290)) = box36640_6_gram50_run56 := by decide +kernel

private theorem box36640_6_gram50_run : box36640_6_gram44_right.bind (run row36640Orientation.signs 58 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a9859685759471947183984285429042a9519051405182a681a674659654865482549154a0525042) = box36640_6_gram50_run56 :=
  run_from_eq row36640Orientation.signs 8 50 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a9859685759471947183984285429042a9519051405182a681a674659654865482549154a0525042 box36640_6_gram50_run0_eq (run_from_eq row36640Orientation.signs 8 42 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a9859685759471947183984285429042a9519051405182a6 box36640_6_gram50_run8_eq (run_from_eq row36640Orientation.signs 8 34 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a985968575947194 box36640_6_gram50_run16_eq (run_from_eq row36640Orientation.signs 8 26 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a3713120 box36640_6_gram50_run24_eq (run_from_eq row36640Orientation.signs 8 18 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341 box36640_6_gram50_run32_eq (run_from_eq row36640Orientation.signs 8 10 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398 box36640_6_gram50_run40_eq (run_from_eq row36640Orientation.signs 8 2 0x9321329021909210907370a19361312063a83298 box36640_6_gram50_run48_eq (box36640_6_gram50_run56_eq)))))))

def box36640_6_gram50 : Tree 11 := .close 58 0x9321329021909210907370a19361312063a8329893a7938771838753a391534131205398329893a79387436587a3a391a3715341312043103298938787a37183a37131203298938787a3a371a9859685759471947183984285429042a9519051405182a681a674659654865482549154a0525042
private theorem box36640_6_gram50_checked : box36640_6_gram50.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram50_run (by decide +kernel)

def box36640_6_gram44 : Tree 11 := .split 4 0x31203210a2652165 4 5 (124807554683949) box36640_6_gram45 box36640_6_gram50
private theorem box36640_6_gram44_checked : box36640_6_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram44_run box36640_6_gram44_left_eq box36640_6_gram44_right_eq box36640_6_gram45_checked box36640_6_gram50_checked

def box36640_6_gram42 : Tree 11 := .split 0 0x0 5 6 (41296132457326) box36640_6_gram43 box36640_6_gram44
private theorem box36640_6_gram42_checked : box36640_6_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram42_run box36640_6_gram42_left_eq box36640_6_gram42_right_eq box36640_6_gram43_checked box36640_6_gram44_checked

private def box36640_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram41_right.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051504182a686a482545042a4514051))).map Grid.toRows)
private def box36640_6_gram51_run0 : Option (Grid 11) := box36640_6_gram51_run0Rows.map Grid.ofRows
private theorem box36640_6_gram51_run0_eq : (box36640_6_gram41_right.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051504182a686a482545042a4514051)) = box36640_6_gram51_run0 := by decide +kernel

private def box36640_6_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram51_run0.bind (run row36640Orientation.signs 7 0x4130432031203298928598428542))).map Grid.toRows)
private def box36640_6_gram51_run8 : Option (Grid 11) := box36640_6_gram51_run8Rows.map Grid.ofRows
private theorem box36640_6_gram51_run8_eq : (box36640_6_gram51_run0.bind (run row36640Orientation.signs 7 0x4130432031203298928598428542)) = box36640_6_gram51_run8 := by decide +kernel

private theorem box36640_6_gram51_run : box36640_6_gram41_right.bind (run row36640Orientation.signs 15 0x41304320312032989285984285424051504182a686a482545042a4514051) = box36640_6_gram51_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x41304320312032989285984285424051504182a686a482545042a4514051 box36640_6_gram51_run0_eq (box36640_6_gram51_run8_eq)

def box36640_6_gram51 : Tree 11 := .close 15 0x41304320312032989285984285424051504182a686a482545042a4514051
private theorem box36640_6_gram51_checked : box36640_6_gram51.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram51_run (by decide +kernel)

def box36640_6_gram41 : Tree 11 := .split 4 0x3120321021a6a265 4 5 (148947299586739) box36640_6_gram42 box36640_6_gram51
private theorem box36640_6_gram41_checked : box36640_6_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram41_run box36640_6_gram41_left_eq box36640_6_gram41_right_eq box36640_6_gram42_checked box36640_6_gram51_checked

private def box36640_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram40_right.bind (run row36640Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36640_6_gram52_run0 : Option (Grid 11) := box36640_6_gram52_run0Rows.map Grid.ofRows
private theorem box36640_6_gram52_run0_eq : (box36640_6_gram40_right.bind (run row36640Orientation.signs 1 0x5461)) = box36640_6_gram52_run0 := by decide +kernel

private theorem box36640_6_gram52_run : box36640_6_gram40_right.bind (run row36640Orientation.signs 1 0x5461) = box36640_6_gram52_run0 :=
  box36640_6_gram52_run0_eq

private def box36640_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram52_run0 0 0 5 6 (115670737031980) false).map Grid.toRows)
private def box36640_6_gram52_left : Option (Grid 11) := box36640_6_gram52_leftRows.map Grid.ofRows
private theorem box36640_6_gram52_left_eq : splitChild? row36640Orientation.signs box36640_6_gram52_run0 0 0 5 6 (115670737031980) false = box36640_6_gram52_left := by decide +kernel

private def box36640_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram52_run0 0 0 5 6 (115670737031980) true).map Grid.toRows)
private def box36640_6_gram52_right : Option (Grid 11) := box36640_6_gram52_rightRows.map Grid.ofRows
private theorem box36640_6_gram52_right_eq : splitChild? row36640Orientation.signs box36640_6_gram52_run0 0 0 5 6 (115670737031980) true = box36640_6_gram52_right := by decide +kernel

private def box36640_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram52_left.bind (run row36640Orientation.signs 6 0x312032105398216521a6a265))).map Grid.toRows)
private def box36640_6_gram53_run0 : Option (Grid 11) := box36640_6_gram53_run0Rows.map Grid.ofRows
private theorem box36640_6_gram53_run0_eq : (box36640_6_gram52_left.bind (run row36640Orientation.signs 6 0x312032105398216521a6a265)) = box36640_6_gram53_run0 := by decide +kernel

private theorem box36640_6_gram53_run : box36640_6_gram52_left.bind (run row36640Orientation.signs 6 0x312032105398216521a6a265) = box36640_6_gram53_run0 :=
  box36640_6_gram53_run0_eq

private def box36640_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram53_run0 0 0 4 5 (135618977967702) false).map Grid.toRows)
private def box36640_6_gram53_left : Option (Grid 11) := box36640_6_gram53_leftRows.map Grid.ofRows
private theorem box36640_6_gram53_left_eq : splitChild? row36640Orientation.signs box36640_6_gram53_run0 0 0 4 5 (135618977967702) false = box36640_6_gram53_left := by decide +kernel

private def box36640_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram53_run0 0 0 4 5 (135618977967702) true).map Grid.toRows)
private def box36640_6_gram53_right : Option (Grid 11) := box36640_6_gram53_rightRows.map Grid.ofRows
private theorem box36640_6_gram53_right_eq : splitChild? row36640Orientation.signs box36640_6_gram53_run0 0 0 4 5 (135618977967702) true = box36640_6_gram53_right := by decide +kernel

private def box36640_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram53_left.bind (run row36640Orientation.signs 4 0x7294746586549154))).map Grid.toRows)
private def box36640_6_gram54_run0 : Option (Grid 11) := box36640_6_gram54_run0Rows.map Grid.ofRows
private theorem box36640_6_gram54_run0_eq : (box36640_6_gram53_left.bind (run row36640Orientation.signs 4 0x7294746586549154)) = box36640_6_gram54_run0 := by decide +kernel

private theorem box36640_6_gram54_run : box36640_6_gram53_left.bind (run row36640Orientation.signs 4 0x7294746586549154) = box36640_6_gram54_run0 :=
  box36640_6_gram54_run0_eq

private def box36640_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram54_run0 0 0 5 6 (97077085888316) false).map Grid.toRows)
private def box36640_6_gram54_left : Option (Grid 11) := box36640_6_gram54_leftRows.map Grid.ofRows
private theorem box36640_6_gram54_left_eq : splitChild? row36640Orientation.signs box36640_6_gram54_run0 0 0 5 6 (97077085888316) false = box36640_6_gram54_left := by decide +kernel

private def box36640_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram54_run0 0 0 5 6 (97077085888316) true).map Grid.toRows)
private def box36640_6_gram54_right : Option (Grid 11) := box36640_6_gram54_rightRows.map Grid.ofRows
private theorem box36640_6_gram54_right_eq : splitChild? row36640Orientation.signs box36640_6_gram54_run0 0 0 5 6 (97077085888316) true = box36640_6_gram54_right := by decide +kernel

private def box36640_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram54_left.bind (run row36640Orientation.signs 8 0x3120321043979382312032103120321082a6a2652165))).map Grid.toRows)
private def box36640_6_gram55_run0 : Option (Grid 11) := box36640_6_gram55_run0Rows.map Grid.ofRows
private theorem box36640_6_gram55_run0_eq : (box36640_6_gram54_left.bind (run row36640Orientation.signs 8 0x3120321043979382312032103120321082a6a2652165)) = box36640_6_gram55_run0 := by decide +kernel

private def box36640_6_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram55_run0.bind (run row36640Orientation.signs 3 0x312032104397))).map Grid.toRows)
private def box36640_6_gram55_run8 : Option (Grid 11) := box36640_6_gram55_run8Rows.map Grid.ofRows
private theorem box36640_6_gram55_run8_eq : (box36640_6_gram55_run0.bind (run row36640Orientation.signs 3 0x312032104397)) = box36640_6_gram55_run8 := by decide +kernel

private theorem box36640_6_gram55_run : box36640_6_gram54_left.bind (run row36640Orientation.signs 11 0x3120321043979382312032103120321082a6a2652165) = box36640_6_gram55_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x3120321043979382312032103120321082a6a2652165 box36640_6_gram55_run0_eq (box36640_6_gram55_run8_eq)

private def box36640_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram55_run8 0 0 4 5 (118143393874430) false).map Grid.toRows)
private def box36640_6_gram55_left : Option (Grid 11) := box36640_6_gram55_leftRows.map Grid.ofRows
private theorem box36640_6_gram55_left_eq : splitChild? row36640Orientation.signs box36640_6_gram55_run8 0 0 4 5 (118143393874430) false = box36640_6_gram55_left := by decide +kernel

private def box36640_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_6_gram55_run8 0 0 4 5 (118143393874430) true).map Grid.toRows)
private def box36640_6_gram55_right : Option (Grid 11) := box36640_6_gram55_rightRows.map Grid.ofRows
private theorem box36640_6_gram55_right_eq : splitChild? row36640Orientation.signs box36640_6_gram55_run8 0 0 4 5 (118143393874430) true = box36640_6_gram55_right := by decide +kernel

private def box36640_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram55_left.bind (run row36640Orientation.signs 8 0x6391637131203298639793879685719487649654825491548542))).map Grid.toRows)
private def box36640_6_gram56_run0 : Option (Grid 11) := box36640_6_gram56_run0Rows.map Grid.ofRows
private theorem box36640_6_gram56_run0_eq : (box36640_6_gram55_left.bind (run row36640Orientation.signs 8 0x6391637131203298639793879685719487649654825491548542)) = box36640_6_gram56_run0 := by decide +kernel

private def box36640_6_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram56_run0.bind (run row36640Orientation.signs 5 0x63916371312032986397))).map Grid.toRows)
private def box36640_6_gram56_run8 : Option (Grid 11) := box36640_6_gram56_run8Rows.map Grid.ofRows
private theorem box36640_6_gram56_run8_eq : (box36640_6_gram56_run0.bind (run row36640Orientation.signs 5 0x63916371312032986397)) = box36640_6_gram56_run8 := by decide +kernel

private theorem box36640_6_gram56_run : box36640_6_gram55_left.bind (run row36640Orientation.signs 13 0x6391637131203298639793879685719487649654825491548542) = box36640_6_gram56_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x6391637131203298639793879685719487649654825491548542 box36640_6_gram56_run0_eq (box36640_6_gram56_run8_eq)

def box36640_6_gram56 : Tree 11 := .close 13 0x6391637131203298639793879685719487649654825491548542
private theorem box36640_6_gram56_checked : box36640_6_gram56.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box36640_6_gram56_run (by decide +kernel)

private def box36640_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram55_right.bind (run row36640Orientation.signs 8 0x312032103298938782a631969685638561948764536496548654915485425341))).map Grid.toRows)
private def box36640_6_gram57_run0 : Option (Grid 11) := box36640_6_gram57_run0Rows.map Grid.ofRows
private theorem box36640_6_gram57_run0_eq : (box36640_6_gram55_right.bind (run row36640Orientation.signs 8 0x312032103298938782a631969685638561948764536496548654915485425341)) = box36640_6_gram57_run0 := by decide +kernel

private def box36640_6_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram57_run0.bind (run row36640Orientation.signs 8 0x312032103298938782a6319696856385))).map Grid.toRows)
private def box36640_6_gram57_run8 : Option (Grid 11) := box36640_6_gram57_run8Rows.map Grid.ofRows
private theorem box36640_6_gram57_run8_eq : (box36640_6_gram57_run0.bind (run row36640Orientation.signs 8 0x312032103298938782a6319696856385)) = box36640_6_gram57_run8 := by decide +kernel

private theorem box36640_6_gram57_run : box36640_6_gram55_right.bind (run row36640Orientation.signs 16 0x312032103298938782a631969685638561948764536496548654915485425341) = box36640_6_gram57_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0x312032103298938782a631969685638561948764536496548654915485425341 box36640_6_gram57_run0_eq (box36640_6_gram57_run8_eq)

def box36640_6_gram57 : Tree 11 := .close 16 0x312032103298938782a631969685638561948764536496548654915485425341
private theorem box36640_6_gram57_checked : box36640_6_gram57.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram57_run (by decide +kernel)

def box36640_6_gram55 : Tree 11 := .split 11 0x3120321043979382312032103120321082a6a2652165 4 5 (118143393874430) box36640_6_gram56 box36640_6_gram57
private theorem box36640_6_gram55_checked : box36640_6_gram55.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram55_run box36640_6_gram55_left_eq box36640_6_gram55_right_eq box36640_6_gram56_checked box36640_6_gram57_checked

private def box36640_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram54_right.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a153413120321053984397938785a682a6a975a4657465a265a1657165216587649654865475626152))).map Grid.toRows)
private def box36640_6_gram58_run0 : Option (Grid 11) := box36640_6_gram58_run0Rows.map Grid.ofRows
private theorem box36640_6_gram58_run0_eq : (box36640_6_gram54_right.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a153413120321053984397938785a682a6a975a4657465a265a1657165216587649654865475626152)) = box36640_6_gram58_run0 := by decide +kernel

private def box36640_6_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram58_run0.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a153413120321053984397938785a682a6a975a4657465a265))).map Grid.toRows)
private def box36640_6_gram58_run8 : Option (Grid 11) := box36640_6_gram58_run8Rows.map Grid.ofRows
private theorem box36640_6_gram58_run8_eq : (box36640_6_gram58_run0.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a153413120321053984397938785a682a6a975a4657465a265)) = box36640_6_gram58_run8 := by decide +kernel

private def box36640_6_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram58_run8.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a15341312032105398))).map Grid.toRows)
private def box36640_6_gram58_run16 : Option (Grid 11) := box36640_6_gram58_run16Rows.map Grid.ofRows
private theorem box36640_6_gram58_run16_eq : (box36640_6_gram58_run8.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a15341312032105398)) = box36640_6_gram58_run16 := by decide +kernel

private def box36640_6_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram58_run16.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764))).map Grid.toRows)
private def box36640_6_gram58_run24 : Option (Grid 11) := box36640_6_gram58_run24Rows.map Grid.ofRows
private theorem box36640_6_gram58_run24_eq : (box36640_6_gram58_run16.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764)) = box36640_6_gram58_run24 := by decide +kernel

private def box36640_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram58_run24.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371))).map Grid.toRows)
private def box36640_6_gram58_run32 : Option (Grid 11) := box36640_6_gram58_run32Rows.map Grid.ofRows
private theorem box36640_6_gram58_run32_eq : (box36640_6_gram58_run24.bind (run row36640Orientation.signs 8 0x954343a2a49243929382438253626371)) = box36640_6_gram58_run32 := by decide +kernel

private theorem box36640_6_gram58_run : box36640_6_gram54_right.bind (run row36640Orientation.signs 40 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a153413120321053984397938785a682a6a975a4657465a265a1657165216587649654865475626152) = box36640_6_gram58_run32 :=
  run_from_eq row36640Orientation.signs 8 32 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a153413120321053984397938785a682a6a975a4657465a265a1657165216587649654865475626152 box36640_6_gram58_run0_eq (run_from_eq row36640Orientation.signs 8 24 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a153413120321053984397938785a682a6a975a4657465a265 box36640_6_gram58_run8_eq (run_from_eq row36640Orientation.signs 8 16 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a15341312032105398 box36640_6_gram58_run16_eq (run_from_eq row36640Orientation.signs 8 8 0x954343a2a49243929382438253626371321063a8a38793873196638571948764 box36640_6_gram58_run24_eq (box36640_6_gram58_run32_eq))))

def box36640_6_gram58 : Tree 11 := .close 40 0x954343a2a49243929382438253626371321063a8a38793873196638571948764a3929382a94296a153413120321053984397938785a682a6a975a4657465a265a1657165216587649654865475626152
private theorem box36640_6_gram58_checked : box36640_6_gram58.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram58_run (by decide +kernel)

def box36640_6_gram54 : Tree 11 := .split 4 0x7294746586549154 5 6 (97077085888316) box36640_6_gram55 box36640_6_gram58
private theorem box36640_6_gram54_checked : box36640_6_gram54.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram54_run box36640_6_gram54_left_eq box36640_6_gram54_right_eq box36640_6_gram55_checked box36640_6_gram58_checked

private def box36640_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram53_right.bind (run row36640Orientation.signs 8 0x32103296319663858564965486549154))).map Grid.toRows)
private def box36640_6_gram59_run0 : Option (Grid 11) := box36640_6_gram59_run0Rows.map Grid.ofRows
private theorem box36640_6_gram59_run0_eq : (box36640_6_gram53_right.bind (run row36640Orientation.signs 8 0x32103296319663858564965486549154)) = box36640_6_gram59_run0 := by decide +kernel

private theorem box36640_6_gram59_run : box36640_6_gram53_right.bind (run row36640Orientation.signs 8 0x32103296319663858564965486549154) = box36640_6_gram59_run0 :=
  box36640_6_gram59_run0_eq

def box36640_6_gram59 : Tree 11 := .close 8 0x32103296319663858564965486549154
private theorem box36640_6_gram59_checked : box36640_6_gram59.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram59_run (by decide +kernel)

def box36640_6_gram53 : Tree 11 := .split 6 0x312032105398216521a6a265 4 5 (135618977967702) box36640_6_gram54 box36640_6_gram59
private theorem box36640_6_gram53_checked : box36640_6_gram53.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box36640_6_gram53_run box36640_6_gram53_left_eq box36640_6_gram53_right_eq box36640_6_gram54_checked box36640_6_gram59_checked

private def box36640_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram52_right.bind (run row36640Orientation.signs 8 0x4321213031203210329882a743978296319687657465a26521946384856475649654865491545461))).map Grid.toRows)
private def box36640_6_gram60_run0 : Option (Grid 11) := box36640_6_gram60_run0Rows.map Grid.ofRows
private theorem box36640_6_gram60_run0_eq : (box36640_6_gram52_right.bind (run row36640Orientation.signs 8 0x4321213031203210329882a743978296319687657465a26521946384856475649654865491545461)) = box36640_6_gram60_run0 := by decide +kernel

private def box36640_6_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram60_run0.bind (run row36640Orientation.signs 8 0x4321213031203210329882a743978296319687657465a265))).map Grid.toRows)
private def box36640_6_gram60_run8 : Option (Grid 11) := box36640_6_gram60_run8Rows.map Grid.ofRows
private theorem box36640_6_gram60_run8_eq : (box36640_6_gram60_run0.bind (run row36640Orientation.signs 8 0x4321213031203210329882a743978296319687657465a265)) = box36640_6_gram60_run8 := by decide +kernel

private def box36640_6_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_6_gram60_run8.bind (run row36640Orientation.signs 4 0x4321213031203210))).map Grid.toRows)
private def box36640_6_gram60_run16 : Option (Grid 11) := box36640_6_gram60_run16Rows.map Grid.ofRows
private theorem box36640_6_gram60_run16_eq : (box36640_6_gram60_run8.bind (run row36640Orientation.signs 4 0x4321213031203210)) = box36640_6_gram60_run16 := by decide +kernel

private theorem box36640_6_gram60_run : box36640_6_gram52_right.bind (run row36640Orientation.signs 20 0x4321213031203210329882a743978296319687657465a26521946384856475649654865491545461) = box36640_6_gram60_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x4321213031203210329882a743978296319687657465a26521946384856475649654865491545461 box36640_6_gram60_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x4321213031203210329882a743978296319687657465a265 box36640_6_gram60_run8_eq (box36640_6_gram60_run16_eq))

def box36640_6_gram60 : Tree 11 := .close 20 0x4321213031203210329882a743978296319687657465a26521946384856475649654865491545461
private theorem box36640_6_gram60_checked : box36640_6_gram60.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box36640_6_gram60_run (by decide +kernel)

def box36640_6_gram52 : Tree 11 := .split 1 0x5461 5 6 (115670737031980) box36640_6_gram53 box36640_6_gram60
private theorem box36640_6_gram52_checked : box36640_6_gram52.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram52_run box36640_6_gram52_left_eq box36640_6_gram52_right_eq box36640_6_gram53_checked box36640_6_gram60_checked

def box36640_6_gram40 : Tree 11 := .split 1 0x6542 5 6 (78483434744653) box36640_6_gram41 box36640_6_gram52
private theorem box36640_6_gram40_checked : box36640_6_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_6_gram40_run box36640_6_gram40_left_eq box36640_6_gram40_right_eq box36640_6_gram41_checked box36640_6_gram52_checked

def box36640_6_gram0 : Tree 11 := .split 4 0x9387a975879375a9 4 5 (100667809781159) box36640_6_gram1 box36640_6_gram40
private theorem box36640_6_gram0_checked : box36640_6_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_6_start = true :=
  Tree.checkToFrom_split_eq box36640_6_gram0_run box36640_6_gram0_left_eq box36640_6_gram0_right_eq box36640_6_gram1_checked box36640_6_gram40_checked

def box36640_6 : CoherenceTree 11 := .box box36640_6_gram0

theorem box36640_6_checked : box36640_6.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (196796924326324, 197226789392319)) (t := box36640_6_gram0)
    box36640_6_start_eq box36640_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
