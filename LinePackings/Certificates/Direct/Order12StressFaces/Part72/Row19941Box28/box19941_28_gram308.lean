module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram288_right.bind (run row19941Orientation.signs 6 0xa2b5a5b454b1b251b051b731))).map Grid.toRows)
private def box19941_28_gram308_run0 : Option (Grid 12) := box19941_28_gram308_run0Rows.map Grid.ofRows
private theorem box19941_28_gram308_run0_eq : (box19941_28_gram288_right.bind (run row19941Orientation.signs 6 0xa2b5a5b454b1b251b051b731)) = box19941_28_gram308_run0 := by decide +kernel

private theorem box19941_28_gram308_run : box19941_28_gram288_right.bind (run row19941Orientation.signs 6 0xa2b5a5b454b1b251b051b731) = box19941_28_gram308_run0 :=
  box19941_28_gram308_run0_eq

private def box19941_28_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram308_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram308_left : Option (Grid 12) := box19941_28_gram308_leftRows.map Grid.ofRows
private theorem box19941_28_gram308_left_eq : splitChild? row19941Orientation.signs box19941_28_gram308_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram308_left := by decide +kernel

private def box19941_28_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram308_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram308_right : Option (Grid 12) := box19941_28_gram308_rightRows.map Grid.ofRows
private theorem box19941_28_gram308_right_eq : splitChild? row19941Orientation.signs box19941_28_gram308_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram308_right := by decide +kernel

private def box19941_28_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram308_left.bind (run row19941Orientation.signs 12 0x6052653265206320605250b16571b073708187b381b3b731))).map Grid.toRows)
private def box19941_28_gram309_run0 : Option (Grid 12) := box19941_28_gram309_run0Rows.map Grid.ofRows
private theorem box19941_28_gram309_run0_eq : (box19941_28_gram308_left.bind (run row19941Orientation.signs 12 0x6052653265206320605250b16571b073708187b381b3b731)) = box19941_28_gram309_run0 := by decide +kernel

private theorem box19941_28_gram309_run : box19941_28_gram308_left.bind (run row19941Orientation.signs 12 0x6052653265206320605250b16571b073708187b381b3b731) = box19941_28_gram309_run0 :=
  box19941_28_gram309_run0_eq

private def box19941_28_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram309_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram309_left : Option (Grid 12) := box19941_28_gram309_leftRows.map Grid.ofRows
private theorem box19941_28_gram309_left_eq : splitChild? row19941Orientation.signs box19941_28_gram309_run0 0 0 4 11 (62597051295646) false = box19941_28_gram309_left := by decide +kernel

private def box19941_28_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram309_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram309_right : Option (Grid 12) := box19941_28_gram309_rightRows.map Grid.ofRows
private theorem box19941_28_gram309_right_eq : splitChild? row19941Orientation.signs box19941_28_gram309_run0 0 0 4 11 (62597051295646) true = box19941_28_gram309_right := by decide +kernel

private def box19941_28_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram309_left.bind (run row19941Orientation.signs 12 0xa253215384b0a653a3415341403143baa5b4a1b454b143b1))).map Grid.toRows)
private def box19941_28_gram310_run0 : Option (Grid 12) := box19941_28_gram310_run0Rows.map Grid.ofRows
private theorem box19941_28_gram310_run0_eq : (box19941_28_gram309_left.bind (run row19941Orientation.signs 12 0xa253215384b0a653a3415341403143baa5b4a1b454b143b1)) = box19941_28_gram310_run0 := by decide +kernel

private theorem box19941_28_gram310_run : box19941_28_gram309_left.bind (run row19941Orientation.signs 12 0xa253215384b0a653a3415341403143baa5b4a1b454b143b1) = box19941_28_gram310_run0 :=
  box19941_28_gram310_run0_eq

private def box19941_28_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram310_run0 0 0 1 11 (90779292159760) false).map Grid.toRows)
private def box19941_28_gram310_left : Option (Grid 12) := box19941_28_gram310_leftRows.map Grid.ofRows
private theorem box19941_28_gram310_left_eq : splitChild? row19941Orientation.signs box19941_28_gram310_run0 0 0 1 11 (90779292159760) false = box19941_28_gram310_left := by decide +kernel

private def box19941_28_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram310_run0 0 0 1 11 (90779292159760) true).map Grid.toRows)
private def box19941_28_gram310_right : Option (Grid 12) := box19941_28_gram310_rightRows.map Grid.ofRows
private theorem box19941_28_gram310_right_eq : splitChild? row19941Orientation.signs box19941_28_gram310_run0 0 0 1 11 (90779292159760) true = box19941_28_gram310_right := by decide +kernel

private def box19941_28_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram310_left.bind (run row19941Orientation.signs 32 0x61b460b4b6a7215364b0a6302130321060b4213063203210b6a7a63021306320321060b421533210b6a7a63021306320321060b421303210b6a721539781b6715341403184b06120321043ba60b49184b671a341403164b0a630213063206120321043ba80732153b6714351a051a341534171bab6a7a5b4a1b487b370b3605254b150b1b051b731))).map Grid.toRows)
private def box19941_28_gram311_run0 : Option (Grid 12) := box19941_28_gram311_run0Rows.map Grid.ofRows
private theorem box19941_28_gram311_run0_eq : (box19941_28_gram310_left.bind (run row19941Orientation.signs 32 0x61b460b4b6a7215364b0a6302130321060b4213063203210b6a7a63021306320321060b421533210b6a7a63021306320321060b421303210b6a721539781b6715341403184b06120321043ba60b49184b671a341403164b0a630213063206120321043ba80732153b6714351a051a341534171bab6a7a5b4a1b487b370b3605254b150b1b051b731)) = box19941_28_gram311_run0 := by decide +kernel

private def box19941_28_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram311_run0.bind (run row19941Orientation.signs 32 0x61b460b4b6a7215364b0a6302130321060b4213063203210b6a7a63021306320321060b421533210b6a7a63021306320321060b421303210b6a721539781b6715341403184b06120))).map Grid.toRows)
private def box19941_28_gram311_run32 : Option (Grid 12) := box19941_28_gram311_run32Rows.map Grid.ofRows
private theorem box19941_28_gram311_run32_eq : (box19941_28_gram311_run0.bind (run row19941Orientation.signs 32 0x61b460b4b6a7215364b0a6302130321060b4213063203210b6a7a63021306320321060b421533210b6a7a63021306320321060b421303210b6a721539781b6715341403184b06120)) = box19941_28_gram311_run32 := by decide +kernel

private def box19941_28_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram311_run32.bind (run row19941Orientation.signs 4 0x61b460b4b6a72153))).map Grid.toRows)
private def box19941_28_gram311_run64 : Option (Grid 12) := box19941_28_gram311_run64Rows.map Grid.ofRows
private theorem box19941_28_gram311_run64_eq : (box19941_28_gram311_run32.bind (run row19941Orientation.signs 4 0x61b460b4b6a72153)) = box19941_28_gram311_run64 := by decide +kernel

private theorem box19941_28_gram311_run : box19941_28_gram310_left.bind (run row19941Orientation.signs 68 0x61b460b4b6a7215364b0a6302130321060b4213063203210b6a7a63021306320321060b421533210b6a7a63021306320321060b421303210b6a721539781b6715341403184b06120321043ba60b49184b671a341403164b0a630213063206120321043ba80732153b6714351a051a341534171bab6a7a5b4a1b487b370b3605254b150b1b051b731) = box19941_28_gram311_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x61b460b4b6a7215364b0a6302130321060b4213063203210b6a7a63021306320321060b421533210b6a7a63021306320321060b421303210b6a721539781b6715341403184b06120321043ba60b49184b671a341403164b0a630213063206120321043ba80732153b6714351a051a341534171bab6a7a5b4a1b487b370b3605254b150b1b051b731 box19941_28_gram311_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x61b460b4b6a7215364b0a6302130321060b4213063203210b6a7a63021306320321060b421533210b6a7a63021306320321060b421303210b6a721539781b6715341403184b06120 box19941_28_gram311_run32_eq (box19941_28_gram311_run64_eq))

private def box19941_28_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram311_run64 0 0 3 11 (-113325084851053) false).map Grid.toRows)
private def box19941_28_gram311_left : Option (Grid 12) := box19941_28_gram311_leftRows.map Grid.ofRows
private theorem box19941_28_gram311_left_eq : splitChild? row19941Orientation.signs box19941_28_gram311_run64 0 0 3 11 (-113325084851053) false = box19941_28_gram311_left := by decide +kernel

private def box19941_28_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram311_run64 0 0 3 11 (-113325084851053) true).map Grid.toRows)
private def box19941_28_gram311_right : Option (Grid 12) := box19941_28_gram311_rightRows.map Grid.ofRows
private theorem box19941_28_gram311_right_eq : splitChild? row19941Orientation.signs box19941_28_gram311_run64 0 0 3 11 (-113325084851053) true = box19941_28_gram311_right := by decide +kernel

private def box19941_28_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram311_left.bind (run row19941Orientation.signs 32 0x84b0849040988094b0a380a3a063a65390626052653250b1927197617261a34153419041403184b063b061b0b6302130321043bab6a761b460b49184a8b381b371b3b0737253215364b1a3b153b143b140b1b671b731b031213061203210))).map Grid.toRows)
private def box19941_28_gram312_run0 : Option (Grid 12) := box19941_28_gram312_run0Rows.map Grid.ofRows
private theorem box19941_28_gram312_run0_eq : (box19941_28_gram311_left.bind (run row19941Orientation.signs 32 0x84b0849040988094b0a380a3a063a65390626052653250b1927197617261a34153419041403184b063b061b0b6302130321043bab6a761b460b49184a8b381b371b3b0737253215364b1a3b153b143b140b1b671b731b031213061203210)) = box19941_28_gram312_run0 := by decide +kernel

private def box19941_28_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram312_run0.bind (run row19941Orientation.signs 15 0x84b0849040988094b0a380a3a063a65390626052653250b1927197617261))).map Grid.toRows)
private def box19941_28_gram312_run32 : Option (Grid 12) := box19941_28_gram312_run32Rows.map Grid.ofRows
private theorem box19941_28_gram312_run32_eq : (box19941_28_gram312_run0.bind (run row19941Orientation.signs 15 0x84b0849040988094b0a380a3a063a65390626052653250b1927197617261)) = box19941_28_gram312_run32 := by decide +kernel

private theorem box19941_28_gram312_run : box19941_28_gram311_left.bind (run row19941Orientation.signs 47 0x84b0849040988094b0a380a3a063a65390626052653250b1927197617261a34153419041403184b063b061b0b6302130321043bab6a761b460b49184a8b381b371b3b0737253215364b1a3b153b143b140b1b671b731b031213061203210) = box19941_28_gram312_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x84b0849040988094b0a380a3a063a65390626052653250b1927197617261a34153419041403184b063b061b0b6302130321043bab6a761b460b49184a8b381b371b3b0737253215364b1a3b153b143b140b1b671b731b031213061203210 box19941_28_gram312_run0_eq (box19941_28_gram312_run32_eq)

def box19941_28_gram312 : Tree 12 := .close 47 0x84b0849040988094b0a380a3a063a65390626052653250b1927197617261a34153419041403184b063b061b0b6302130321043bab6a761b460b49184a8b381b371b3b0737253215364b1a3b153b143b140b1b671b731b031213061203210
private theorem box19941_28_gram312_checked : box19941_28_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram311_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram312_run (by decide +kernel)

private def box19941_28_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram311_right.bind (run row19941Orientation.signs 32 0x80949062923193b891b460b4b980b940b6a7906292b1b251904184b0b980b940a630907660b491848173807321536052653250b1978153419041403184b043ba87b381b3a0b370b3b073))).map Grid.toRows)
private def box19941_28_gram313_run0 : Option (Grid 12) := box19941_28_gram313_run0Rows.map Grid.ofRows
private theorem box19941_28_gram313_run0_eq : (box19941_28_gram311_right.bind (run row19941Orientation.signs 32 0x80949062923193b891b460b4b980b940b6a7906292b1b251904184b0b980b940a630907660b491848173807321536052653250b1978153419041403184b043ba87b381b3a0b370b3b073)) = box19941_28_gram313_run0 := by decide +kernel

private def box19941_28_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram313_run0.bind (run row19941Orientation.signs 5 0x80949062923193b891b4))).map Grid.toRows)
private def box19941_28_gram313_run32 : Option (Grid 12) := box19941_28_gram313_run32Rows.map Grid.ofRows
private theorem box19941_28_gram313_run32_eq : (box19941_28_gram313_run0.bind (run row19941Orientation.signs 5 0x80949062923193b891b4)) = box19941_28_gram313_run32 := by decide +kernel

private theorem box19941_28_gram313_run : box19941_28_gram311_right.bind (run row19941Orientation.signs 37 0x80949062923193b891b460b4b980b940b6a7906292b1b251904184b0b980b940a630907660b491848173807321536052653250b1978153419041403184b043ba87b381b3a0b370b3b073) = box19941_28_gram313_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x80949062923193b891b460b4b980b940b6a7906292b1b251904184b0b980b940a630907660b491848173807321536052653250b1978153419041403184b043ba87b381b3a0b370b3b073 box19941_28_gram313_run0_eq (box19941_28_gram313_run32_eq)

def box19941_28_gram313 : Tree 12 := .close 37 0x80949062923193b891b460b4b980b940b6a7906292b1b251904184b0b980b940a630907660b491848173807321536052653250b1978153419041403184b043ba87b381b3a0b370b3b073
private theorem box19941_28_gram313_checked : box19941_28_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram311_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram313_run (by decide +kernel)

def box19941_28_gram311 : Tree 12 := .split 68 0x61b460b4b6a7215364b0a6302130321060b4213063203210b6a7a63021306320321060b421533210b6a7a63021306320321060b421303210b6a721539781b6715341403184b06120321043ba60b49184b671a341403164b0a630213063206120321043ba80732153b6714351a051a341534171bab6a7a5b4a1b487b370b3605254b150b1b051b731 3 11 (-113325084851053) box19941_28_gram312 box19941_28_gram313
private theorem box19941_28_gram311_checked : box19941_28_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram310_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram311_run box19941_28_gram311_left_eq box19941_28_gram311_right_eq box19941_28_gram312_checked box19941_28_gram313_checked

private def box19941_28_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram310_right.bind (run row19941Orientation.signs 32 0x8094906292b1b25184b0b98021303210907660b491748073215360529781b6715341b04190415041403164b0b94074ba43bab6a7918487b381b371b370b3a632653254b1a3b143b1b341b731b031632061203210))).map Grid.toRows)
private def box19941_28_gram314_run0 : Option (Grid 12) := box19941_28_gram314_run0Rows.map Grid.ofRows
private theorem box19941_28_gram314_run0_eq : (box19941_28_gram310_right.bind (run row19941Orientation.signs 32 0x8094906292b1b25184b0b98021303210907660b491748073215360529781b6715341b04190415041403164b0b94074ba43bab6a7918487b381b371b370b3a632653254b1a3b143b1b341b731b031632061203210)) = box19941_28_gram314_run0 := by decide +kernel

private def box19941_28_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram314_run0.bind (run row19941Orientation.signs 10 0x8094906292b1b25184b0b98021303210907660b4))).map Grid.toRows)
private def box19941_28_gram314_run32 : Option (Grid 12) := box19941_28_gram314_run32Rows.map Grid.ofRows
private theorem box19941_28_gram314_run32_eq : (box19941_28_gram314_run0.bind (run row19941Orientation.signs 10 0x8094906292b1b25184b0b98021303210907660b4)) = box19941_28_gram314_run32 := by decide +kernel

private theorem box19941_28_gram314_run : box19941_28_gram310_right.bind (run row19941Orientation.signs 42 0x8094906292b1b25184b0b98021303210907660b491748073215360529781b6715341b04190415041403164b0b94074ba43bab6a7918487b381b371b370b3a632653254b1a3b143b1b341b731b031632061203210) = box19941_28_gram314_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x8094906292b1b25184b0b98021303210907660b491748073215360529781b6715341b04190415041403164b0b94074ba43bab6a7918487b381b371b370b3a632653254b1a3b143b1b341b731b031632061203210 box19941_28_gram314_run0_eq (box19941_28_gram314_run32_eq)

def box19941_28_gram314 : Tree 12 := .close 42 0x8094906292b1b25184b0b98021303210907660b491748073215360529781b6715341b04190415041403164b0b94074ba43bab6a7918487b381b371b370b3a632653254b1a3b143b1b341b731b031632061203210
private theorem box19941_28_gram314_checked : box19941_28_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram310_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram314_run (by decide +kernel)

def box19941_28_gram310 : Tree 12 := .split 12 0xa253215384b0a653a3415341403143baa5b4a1b454b143b1 1 11 (90779292159760) box19941_28_gram311 box19941_28_gram314
private theorem box19941_28_gram310_checked : box19941_28_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram309_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram310_run box19941_28_gram310_left_eq box19941_28_gram310_right_eq box19941_28_gram311_checked box19941_28_gram314_checked

private def box19941_28_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram309_right.bind (run row19941Orientation.signs 31 0xb6a761b460b4a67464b1b6716120b6a760b4a67464b1b6a761b4a67464b1b6716120b6a7a653a341403184b0817380734351703174ba43ba71baa5b4a1b4))).map Grid.toRows)
private def box19941_28_gram315_run0 : Option (Grid 12) := box19941_28_gram315_run0Rows.map Grid.ofRows
private theorem box19941_28_gram315_run0_eq : (box19941_28_gram309_right.bind (run row19941Orientation.signs 31 0xb6a761b460b4a67464b1b6716120b6a760b4a67464b1b6a761b4a67464b1b6716120b6a7a653a341403184b0817380734351703174ba43ba71baa5b4a1b4)) = box19941_28_gram315_run0 := by decide +kernel

private theorem box19941_28_gram315_run : box19941_28_gram309_right.bind (run row19941Orientation.signs 31 0xb6a761b460b4a67464b1b6716120b6a760b4a67464b1b6a761b4a67464b1b6716120b6a7a653a341403184b0817380734351703174ba43ba71baa5b4a1b4) = box19941_28_gram315_run0 :=
  box19941_28_gram315_run0_eq

private def box19941_28_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram315_run0 0 0 1 11 (90779292159760) false).map Grid.toRows)
private def box19941_28_gram315_left : Option (Grid 12) := box19941_28_gram315_leftRows.map Grid.ofRows
private theorem box19941_28_gram315_left_eq : splitChild? row19941Orientation.signs box19941_28_gram315_run0 0 0 1 11 (90779292159760) false = box19941_28_gram315_left := by decide +kernel

private def box19941_28_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram315_run0 0 0 1 11 (90779292159760) true).map Grid.toRows)
private def box19941_28_gram315_right : Option (Grid 12) := box19941_28_gram315_rightRows.map Grid.ofRows
private theorem box19941_28_gram315_right_eq : splitChild? row19941Orientation.signs box19941_28_gram315_run0 0 0 1 11 (90779292159760) true = box19941_28_gram315_right := by decide +kernel

private def box19941_28_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram315_left.bind (run row19941Orientation.signs 21 0xb6a7a63060b4b6714351a05163206120a5b4a1b460b487b3605264b154b1a3b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_28_gram316_run0 : Option (Grid 12) := box19941_28_gram316_run0Rows.map Grid.ofRows
private theorem box19941_28_gram316_run0_eq : (box19941_28_gram315_left.bind (run row19941Orientation.signs 21 0xb6a7a63060b4b6714351a05163206120a5b4a1b460b487b3605264b154b1a3b150b140b1b671b051b731)) = box19941_28_gram316_run0 := by decide +kernel

private theorem box19941_28_gram316_run : box19941_28_gram315_left.bind (run row19941Orientation.signs 21 0xb6a7a63060b4b6714351a05163206120a5b4a1b460b487b3605264b154b1a3b150b140b1b671b051b731) = box19941_28_gram316_run0 :=
  box19941_28_gram316_run0_eq

private def box19941_28_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram316_run0 0 0 4 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram316_left : Option (Grid 12) := box19941_28_gram316_leftRows.map Grid.ofRows
private theorem box19941_28_gram316_left_eq : splitChild? row19941Orientation.signs box19941_28_gram316_run0 0 0 4 11 (68233499468469) false = box19941_28_gram316_left := by decide +kernel

private def box19941_28_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram316_run0 0 0 4 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram316_right : Option (Grid 12) := box19941_28_gram316_rightRows.map Grid.ofRows
private theorem box19941_28_gram316_right_eq : splitChild? row19941Orientation.signs box19941_28_gram316_run0 0 0 4 11 (68233499468469) true = box19941_28_gram316_right := by decide +kernel

private def box19941_28_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram316_left.bind (run row19941Orientation.signs 32 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653506261526052653264b150b184b063a06370b630a630613021303210637561b460b4b65481b3b0732153653264b19781b671a051b341a34153414031637021306120321061b460b4817380732153605264b150b140b143a1b6714351534190417031612075ba43ba71baa5b4a1b460b4918487b381b3b07354b140b1b34184b0))).map Grid.toRows)
private def box19941_28_gram317_run0 : Option (Grid 12) := box19941_28_gram317_run0Rows.map Grid.ofRows
private theorem box19941_28_gram317_run0_eq : (box19941_28_gram316_left.bind (run row19941Orientation.signs 32 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653506261526052653264b150b184b063a06370b630a630613021303210637561b460b4b65481b3b0732153653264b19781b671a051b341a34153414031637021306120321061b460b4817380732153605264b150b140b143a1b6714351534190417031612075ba43ba71baa5b4a1b460b4918487b381b3b07354b140b1b34184b0)) = box19941_28_gram317_run0 := by decide +kernel

private def box19941_28_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram317_run0.bind (run row19941Orientation.signs 32 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653506261526052653264b150b184b063a06370b630a630613021303210637561b460b4b65481b3b0732153653264b19781b671a051b341a3415341403163702130))).map Grid.toRows)
private def box19941_28_gram317_run32 : Option (Grid 12) := box19941_28_gram317_run32Rows.map Grid.ofRows
private theorem box19941_28_gram317_run32_eq : (box19941_28_gram317_run0.bind (run row19941Orientation.signs 32 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653506261526052653264b150b184b063a06370b630a630613021303210637561b460b4b65481b3b0732153653264b19781b671a051b341a3415341403163702130)) = box19941_28_gram317_run32 := by decide +kernel

private def box19941_28_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram317_run32.bind (run row19941Orientation.signs 27 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653))).map Grid.toRows)
private def box19941_28_gram317_run64 : Option (Grid 12) := box19941_28_gram317_run64Rows.map Grid.ofRows
private theorem box19941_28_gram317_run64_eq : (box19941_28_gram317_run32.bind (run row19941Orientation.signs 27 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653)) = box19941_28_gram317_run64 := by decide +kernel

private theorem box19941_28_gram317_run : box19941_28_gram316_left.bind (run row19941Orientation.signs 91 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653506261526052653264b150b184b063a06370b630a630613021303210637561b460b4b65481b3b0732153653264b19781b671a051b341a34153414031637021306120321061b460b4817380732153605264b150b140b143a1b6714351534190417031612075ba43ba71baa5b4a1b460b4918487b381b3b07354b140b1b34184b0) = box19941_28_gram317_run64 :=
  run_from_eq row19941Orientation.signs 32 59 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653506261526052653264b150b184b063a06370b630a630613021303210637561b460b4b65481b3b0732153653264b19781b671a051b341a34153414031637021306120321061b460b4817380732153605264b150b140b143a1b6714351534190417031612075ba43ba71baa5b4a1b460b4918487b381b3b07354b140b1b34184b0 box19941_28_gram317_run0_eq (run_from_eq row19941Orientation.signs 32 27 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653506261526052653264b150b184b063a06370b630a630613021303210637561b460b4b65481b3b0732153653264b19781b671a051b341a3415341403163702130 box19941_28_gram317_run32_eq (box19941_28_gram317_run64_eq))

def box19941_28_gram317 : Tree 12 := .close 91 0xb980b94040988094b05480b3b06390625062b6a1927197617261b05184b063b02130321021b561a5b26561b460b49184b654b054a653506261526052653264b150b184b063a06370b630a630613021303210637561b460b4b65481b3b0732153653264b19781b671a051b341a34153414031637021306120321061b460b4817380732153605264b150b140b143a1b6714351534190417031612075ba43ba71baa5b4a1b460b4918487b381b3b07354b140b1b34184b0
private theorem box19941_28_gram317_checked : box19941_28_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram316_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram317_run (by decide +kernel)

private def box19941_28_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram316_right.bind (run row19941Orientation.signs 32 0xb6a1b691a671b98061a7a67575b461b49174807390626152653264b175a1b6719271976172517541904163b063707230612074bab6a761b460b4b674917487b364b1b7a19781703174ba71baa5b4a1b461b4918454b184b0))).map Grid.toRows)
private def box19941_28_gram318_run0 : Option (Grid 12) := box19941_28_gram318_run0Rows.map Grid.ofRows
private theorem box19941_28_gram318_run0_eq : (box19941_28_gram316_right.bind (run row19941Orientation.signs 32 0xb6a1b691a671b98061a7a67575b461b49174807390626152653264b175a1b6719271976172517541904163b063707230612074bab6a761b460b4b674917487b364b1b7a19781703174ba71baa5b4a1b461b4918454b184b0)) = box19941_28_gram318_run0 := by decide +kernel

private def box19941_28_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram318_run0.bind (run row19941Orientation.signs 12 0xb6a1b691a671b98061a7a67575b461b49174807390626152))).map Grid.toRows)
private def box19941_28_gram318_run32 : Option (Grid 12) := box19941_28_gram318_run32Rows.map Grid.ofRows
private theorem box19941_28_gram318_run32_eq : (box19941_28_gram318_run0.bind (run row19941Orientation.signs 12 0xb6a1b691a671b98061a7a67575b461b49174807390626152)) = box19941_28_gram318_run32 := by decide +kernel

private theorem box19941_28_gram318_run : box19941_28_gram316_right.bind (run row19941Orientation.signs 44 0xb6a1b691a671b98061a7a67575b461b49174807390626152653264b175a1b6719271976172517541904163b063707230612074bab6a761b460b4b674917487b364b1b7a19781703174ba71baa5b4a1b461b4918454b184b0) = box19941_28_gram318_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb6a1b691a671b98061a7a67575b461b49174807390626152653264b175a1b6719271976172517541904163b063707230612074bab6a761b460b4b674917487b364b1b7a19781703174ba71baa5b4a1b461b4918454b184b0 box19941_28_gram318_run0_eq (box19941_28_gram318_run32_eq)

def box19941_28_gram318 : Tree 12 := .close 44 0xb6a1b691a671b98061a7a67575b461b49174807390626152653264b175a1b6719271976172517541904163b063707230612074bab6a761b460b4b674917487b364b1b7a19781703174ba71baa5b4a1b461b4918454b184b0
private theorem box19941_28_gram318_checked : box19941_28_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram316_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram318_run (by decide +kernel)

def box19941_28_gram316 : Tree 12 := .split 21 0xb6a7a63060b4b6714351a05163206120a5b4a1b460b487b3605264b154b1a3b150b140b1b671b051b731 4 11 (68233499468469) box19941_28_gram317 box19941_28_gram318
private theorem box19941_28_gram316_checked : box19941_28_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram315_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram316_run box19941_28_gram316_left_eq box19941_28_gram316_right_eq box19941_28_gram317_checked box19941_28_gram318_checked

private def box19941_28_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram315_right.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1403184b0b9802130321043ba907621b560b4b974917487b370b3b0738073b25364b1a3b153b143b19781b671b251b3419041403161802130321074ba43ba71bab6a786a7b265a1b461b49184a8b387b381b321536052a6b153b143b150b1b671b341b731b0316120))).map Grid.toRows)
private def box19941_28_gram319_run0 : Option (Grid 12) := box19941_28_gram319_run0Rows.map Grid.ofRows
private theorem box19941_28_gram319_run0_eq : (box19941_28_gram315_right.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1403184b0b9802130321043ba907621b560b4b974917487b370b3b0738073b25364b1a3b153b143b19781b671b251b3419041403161802130321074ba43ba71bab6a786a7b265a1b461b49184a8b387b381b321536052a6b153b143b150b1b671b341b731b0316120)) = box19941_28_gram319_run0 := by decide +kernel

private def box19941_28_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram319_run0.bind (run row19941Orientation.signs 26 0x809480739062605292b150b1403184b0b9802130321043ba907621b560b4b974917487b370b3b0738073b25364b1a3b153b143b1))).map Grid.toRows)
private def box19941_28_gram319_run32 : Option (Grid 12) := box19941_28_gram319_run32Rows.map Grid.ofRows
private theorem box19941_28_gram319_run32_eq : (box19941_28_gram319_run0.bind (run row19941Orientation.signs 26 0x809480739062605292b150b1403184b0b9802130321043ba907621b560b4b974917487b370b3b0738073b25364b1a3b153b143b1)) = box19941_28_gram319_run32 := by decide +kernel

private theorem box19941_28_gram319_run : box19941_28_gram315_right.bind (run row19941Orientation.signs 58 0x809480739062605292b150b1403184b0b9802130321043ba907621b560b4b974917487b370b3b0738073b25364b1a3b153b143b19781b671b251b3419041403161802130321074ba43ba71bab6a786a7b265a1b461b49184a8b387b381b321536052a6b153b143b150b1b671b341b731b0316120) = box19941_28_gram319_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x809480739062605292b150b1403184b0b9802130321043ba907621b560b4b974917487b370b3b0738073b25364b1a3b153b143b19781b671b251b3419041403161802130321074ba43ba71bab6a786a7b265a1b461b49184a8b387b381b321536052a6b153b143b150b1b671b341b731b0316120 box19941_28_gram319_run0_eq (box19941_28_gram319_run32_eq)

def box19941_28_gram319 : Tree 12 := .close 58 0x809480739062605292b150b1403184b0b9802130321043ba907621b560b4b974917487b370b3b0738073b25364b1a3b153b143b19781b671b251b3419041403161802130321074ba43ba71bab6a786a7b265a1b461b49184a8b387b381b321536052a6b153b143b150b1b671b341b731b0316120
private theorem box19941_28_gram319_checked : box19941_28_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram315_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram319_run (by decide +kernel)

def box19941_28_gram315 : Tree 12 := .split 31 0xb6a761b460b4a67464b1b6716120b6a760b4a67464b1b6a761b4a67464b1b6716120b6a7a653a341403184b0817380734351703174ba43ba71baa5b4a1b4 1 11 (90779292159760) box19941_28_gram316 box19941_28_gram319
private theorem box19941_28_gram315_checked : box19941_28_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram309_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram315_run box19941_28_gram315_left_eq box19941_28_gram315_right_eq box19941_28_gram316_checked box19941_28_gram319_checked

def box19941_28_gram309 : Tree 12 := .split 12 0x6052653265206320605250b16571b073708187b381b3b731 4 11 (62597051295646) box19941_28_gram310 box19941_28_gram315
private theorem box19941_28_gram309_checked : box19941_28_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram308_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram309_run box19941_28_gram309_left_eq box19941_28_gram309_right_eq box19941_28_gram310_checked box19941_28_gram315_checked

private def box19941_28_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram308_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3))).map Grid.toRows)
private def box19941_28_gram320_run0 : Option (Grid 12) := box19941_28_gram320_run0Rows.map Grid.ofRows
private theorem box19941_28_gram320_run0_eq : (box19941_28_gram308_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3)) = box19941_28_gram320_run0 := by decide +kernel

private theorem box19941_28_gram320_run : box19941_28_gram308_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3) = box19941_28_gram320_run0 :=
  box19941_28_gram320_run0_eq

private def box19941_28_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram320_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram320_left : Option (Grid 12) := box19941_28_gram320_leftRows.map Grid.ofRows
private theorem box19941_28_gram320_left_eq : splitChild? row19941Orientation.signs box19941_28_gram320_run0 0 0 4 11 (62597051295646) false = box19941_28_gram320_left := by decide +kernel

private def box19941_28_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram320_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram320_right : Option (Grid 12) := box19941_28_gram320_rightRows.map Grid.ofRows
private theorem box19941_28_gram320_right_eq : splitChild? row19941Orientation.signs box19941_28_gram320_run0 0 0 4 11 (62597051295646) true = box19941_28_gram320_right := by decide +kernel

private def box19941_28_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram320_left.bind (run row19941Orientation.signs 19 0x2153321070b4b0a374532153a34140312130321075ba21534351a051534143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_28_gram321_run0 : Option (Grid 12) := box19941_28_gram321_run0Rows.map Grid.ofRows
private theorem box19941_28_gram321_run0_eq : (box19941_28_gram320_left.bind (run row19941Orientation.signs 19 0x2153321070b4b0a374532153a34140312130321075ba21534351a051534143baa5b4a1b454b1)) = box19941_28_gram321_run0 := by decide +kernel

private theorem box19941_28_gram321_run : box19941_28_gram320_left.bind (run row19941Orientation.signs 19 0x2153321070b4b0a374532153a34140312130321075ba21534351a051534143baa5b4a1b454b1) = box19941_28_gram321_run0 :=
  box19941_28_gram321_run0_eq

private def box19941_28_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram321_run0 0 0 1 11 (90779292159760) false).map Grid.toRows)
private def box19941_28_gram321_left : Option (Grid 12) := box19941_28_gram321_leftRows.map Grid.ofRows
private theorem box19941_28_gram321_left_eq : splitChild? row19941Orientation.signs box19941_28_gram321_run0 0 0 1 11 (90779292159760) false = box19941_28_gram321_left := by decide +kernel

private def box19941_28_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram321_run0 0 0 1 11 (90779292159760) true).map Grid.toRows)
private def box19941_28_gram321_right : Option (Grid 12) := box19941_28_gram321_rightRows.map Grid.ofRows
private theorem box19941_28_gram321_right_eq : splitChild? row19941Orientation.signs box19941_28_gram321_run0 0 0 1 11 (90779292159760) true = box19941_28_gram321_right := by decide +kernel

private def box19941_28_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram321_left.bind (run row19941Orientation.signs 11 0x5362653253b15341321021b5b25343b1b25121303210))).map Grid.toRows)
private def box19941_28_gram322_run0 : Option (Grid 12) := box19941_28_gram322_run0Rows.map Grid.ofRows
private theorem box19941_28_gram322_run0_eq : (box19941_28_gram321_left.bind (run row19941Orientation.signs 11 0x5362653253b15341321021b5b25343b1b25121303210)) = box19941_28_gram322_run0 := by decide +kernel

private theorem box19941_28_gram322_run : box19941_28_gram321_left.bind (run row19941Orientation.signs 11 0x5362653253b15341321021b5b25343b1b25121303210) = box19941_28_gram322_run0 :=
  box19941_28_gram322_run0_eq

def box19941_28_gram322 : Tree 12 := .close 11 0x5362653253b15341321021b5b25343b1b25121303210
private theorem box19941_28_gram322_checked : box19941_28_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram321_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram322_run (by decide +kernel)

private def box19941_28_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram321_right.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a2535362a34163b0b6303210b6a721b5b2535362b63265326032b6714351b2515341b730a630213063206120321021b570b3b2536052653254b150b1b251b051b7316320))).map Grid.toRows)
private def box19941_28_gram323_run0 : Option (Grid 12) := box19941_28_gram323_run0Rows.map Grid.ofRows
private theorem box19941_28_gram323_run0_eq : (box19941_28_gram321_right.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a2535362a34163b0b6303210b6a721b5b2535362b63265326032b6714351b2515341b730a630213063206120321021b570b3b2536052653254b150b1b251b051b7316320)) = box19941_28_gram323_run0 := by decide +kernel

private def box19941_28_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram323_run0.bind (run row19941Orientation.signs 6 0xb2a3a263a653b253a2535362))).map Grid.toRows)
private def box19941_28_gram323_run32 : Option (Grid 12) := box19941_28_gram323_run32Rows.map Grid.ofRows
private theorem box19941_28_gram323_run32_eq : (box19941_28_gram323_run0.bind (run row19941Orientation.signs 6 0xb2a3a263a653b253a2535362)) = box19941_28_gram323_run32 := by decide +kernel

private theorem box19941_28_gram323_run : box19941_28_gram321_right.bind (run row19941Orientation.signs 38 0xb2a3a263a653b253a2535362a34163b0b6303210b6a721b5b2535362b63265326032b6714351b2515341b730a630213063206120321021b570b3b2536052653254b150b1b251b051b7316320) = box19941_28_gram323_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xb2a3a263a653b253a2535362a34163b0b6303210b6a721b5b2535362b63265326032b6714351b2515341b730a630213063206120321021b570b3b2536052653254b150b1b251b051b7316320 box19941_28_gram323_run0_eq (box19941_28_gram323_run32_eq)

def box19941_28_gram323 : Tree 12 := .close 38 0xb2a3a263a653b253a2535362a34163b0b6303210b6a721b5b2535362b63265326032b6714351b2515341b730a630213063206120321021b570b3b2536052653254b150b1b251b051b7316320
private theorem box19941_28_gram323_checked : box19941_28_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram321_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram323_run (by decide +kernel)

def box19941_28_gram321 : Tree 12 := .split 19 0x2153321070b4b0a374532153a34140312130321075ba21534351a051534143baa5b4a1b454b1 1 11 (90779292159760) box19941_28_gram322 box19941_28_gram323
private theorem box19941_28_gram321_checked : box19941_28_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram320_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram321_run box19941_28_gram321_left_eq box19941_28_gram321_right_eq box19941_28_gram322_checked box19941_28_gram323_checked

private def box19941_28_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram320_right.bind (run row19941Orientation.signs 8 0x653263206052b073703143ba71baa1b4))).map Grid.toRows)
private def box19941_28_gram324_run0 : Option (Grid 12) := box19941_28_gram324_run0Rows.map Grid.ofRows
private theorem box19941_28_gram324_run0_eq : (box19941_28_gram320_right.bind (run row19941Orientation.signs 8 0x653263206052b073703143ba71baa1b4)) = box19941_28_gram324_run0 := by decide +kernel

private theorem box19941_28_gram324_run : box19941_28_gram320_right.bind (run row19941Orientation.signs 8 0x653263206052b073703143ba71baa1b4) = box19941_28_gram324_run0 :=
  box19941_28_gram324_run0_eq

private def box19941_28_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram324_run0 0 0 1 11 (90779292159760) false).map Grid.toRows)
private def box19941_28_gram324_left : Option (Grid 12) := box19941_28_gram324_leftRows.map Grid.ofRows
private theorem box19941_28_gram324_left_eq : splitChild? row19941Orientation.signs box19941_28_gram324_run0 0 0 1 11 (90779292159760) false = box19941_28_gram324_left := by decide +kernel

private def box19941_28_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram324_run0 0 0 1 11 (90779292159760) true).map Grid.toRows)
private def box19941_28_gram324_right : Option (Grid 12) := box19941_28_gram324_rightRows.map Grid.ofRows
private theorem box19941_28_gram324_right_eq : splitChild? row19941Orientation.signs box19941_28_gram324_run0 0 0 1 11 (90779292159760) true = box19941_28_gram324_right := by decide +kernel

private def box19941_28_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram324_left.bind (run row19941Orientation.signs 32 0xb6a79076a25321536152a6326532b671978153419041b73021306320321043ba918487b381b3b073a2532153615260526532a3b150b1b3415341403184b0b73021306320321043bab07380732153a3b1b341a341534143ba87b3a653a5b1a3b14351b730632071baa1b4605254b150b140b1b051))).map Grid.toRows)
private def box19941_28_gram325_run0 : Option (Grid 12) := box19941_28_gram325_run0Rows.map Grid.ofRows
private theorem box19941_28_gram325_run0_eq : (box19941_28_gram324_left.bind (run row19941Orientation.signs 32 0xb6a79076a25321536152a6326532b671978153419041b73021306320321043ba918487b381b3b073a2532153615260526532a3b150b1b3415341403184b0b73021306320321043bab07380732153a3b1b341a341534143ba87b3a653a5b1a3b14351b730632071baa1b4605254b150b140b1b051)) = box19941_28_gram325_run0 := by decide +kernel

private def box19941_28_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram325_run0.bind (run row19941Orientation.signs 26 0xb6a79076a25321536152a6326532b671978153419041b73021306320321043ba918487b381b3b073a2532153615260526532a3b1))).map Grid.toRows)
private def box19941_28_gram325_run32 : Option (Grid 12) := box19941_28_gram325_run32Rows.map Grid.ofRows
private theorem box19941_28_gram325_run32_eq : (box19941_28_gram325_run0.bind (run row19941Orientation.signs 26 0xb6a79076a25321536152a6326532b671978153419041b73021306320321043ba918487b381b3b073a2532153615260526532a3b1)) = box19941_28_gram325_run32 := by decide +kernel

private theorem box19941_28_gram325_run : box19941_28_gram324_left.bind (run row19941Orientation.signs 58 0xb6a79076a25321536152a6326532b671978153419041b73021306320321043ba918487b381b3b073a2532153615260526532a3b150b1b3415341403184b0b73021306320321043bab07380732153a3b1b341a341534143ba87b3a653a5b1a3b14351b730632071baa1b4605254b150b140b1b051) = box19941_28_gram325_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0xb6a79076a25321536152a6326532b671978153419041b73021306320321043ba918487b381b3b073a2532153615260526532a3b150b1b3415341403184b0b73021306320321043bab07380732153a3b1b341a341534143ba87b3a653a5b1a3b14351b730632071baa1b4605254b150b140b1b051 box19941_28_gram325_run0_eq (box19941_28_gram325_run32_eq)

private def box19941_28_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram325_run32 0 0 4 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram325_left : Option (Grid 12) := box19941_28_gram325_leftRows.map Grid.ofRows
private theorem box19941_28_gram325_left_eq : splitChild? row19941Orientation.signs box19941_28_gram325_run32 0 0 4 11 (68233499468469) false = box19941_28_gram325_left := by decide +kernel

private def box19941_28_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram325_run32 0 0 4 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram325_right : Option (Grid 12) := box19941_28_gram325_rightRows.map Grid.ofRows
private theorem box19941_28_gram325_right_eq : splitChild? row19941Orientation.signs box19941_28_gram325_run32 0 0 4 11 (68233499468469) true = box19941_28_gram325_right := by decide +kernel

private def box19941_28_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram325_left.bind (run row19941Orientation.signs 32 0x40966094908480b390626052653250b140b1635190419231b03184b061b0b6802130321093b8b6a760b486949384918484b381b380b340b321538143b043a63243b1b671b34184b064b0b940213063203210))).map Grid.toRows)
private def box19941_28_gram326_run0 : Option (Grid 12) := box19941_28_gram326_run0Rows.map Grid.ofRows
private theorem box19941_28_gram326_run0_eq : (box19941_28_gram325_left.bind (run row19941Orientation.signs 32 0x40966094908480b390626052653250b140b1635190419231b03184b061b0b6802130321093b8b6a760b486949384918484b381b380b340b321538143b043a63243b1b671b34184b064b0b940213063203210)) = box19941_28_gram326_run0 := by decide +kernel

private def box19941_28_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram326_run0.bind (run row19941Orientation.signs 9 0x40966094908480b390626052653250b140b1))).map Grid.toRows)
private def box19941_28_gram326_run32 : Option (Grid 12) := box19941_28_gram326_run32Rows.map Grid.ofRows
private theorem box19941_28_gram326_run32_eq : (box19941_28_gram326_run0.bind (run row19941Orientation.signs 9 0x40966094908480b390626052653250b140b1)) = box19941_28_gram326_run32 := by decide +kernel

private theorem box19941_28_gram326_run : box19941_28_gram325_left.bind (run row19941Orientation.signs 41 0x40966094908480b390626052653250b140b1635190419231b03184b061b0b6802130321093b8b6a760b486949384918484b381b380b340b321538143b043a63243b1b671b34184b064b0b940213063203210) = box19941_28_gram326_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x40966094908480b390626052653250b140b1635190419231b03184b061b0b6802130321093b8b6a760b486949384918484b381b380b340b321538143b043a63243b1b671b34184b064b0b940213063203210 box19941_28_gram326_run0_eq (box19941_28_gram326_run32_eq)

def box19941_28_gram326 : Tree 12 := .close 41 0x40966094908480b390626052653250b140b1635190419231b03184b061b0b6802130321093b8b6a760b486949384918484b381b380b340b321538143b043a63243b1b671b34184b064b0b940213063203210
private theorem box19941_28_gram326_checked : box19941_28_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram325_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram326_run (by decide +kernel)

private def box19941_28_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram325_right.bind (run row19941Orientation.signs 32 0x806486b380b3b65364536052653250b140b1b671b3415341b03184b063b061b0b6a06370b730a630a0b460b4b043804343b140b1b671a051703164b043ba71baa5b4a1b4))).map Grid.toRows)
private def box19941_28_gram327_run0 : Option (Grid 12) := box19941_28_gram327_run0Rows.map Grid.ofRows
private theorem box19941_28_gram327_run0_eq : (box19941_28_gram325_right.bind (run row19941Orientation.signs 32 0x806486b380b3b65364536052653250b140b1b671b3415341b03184b063b061b0b6a06370b730a630a0b460b4b043804343b140b1b671a051703164b043ba71baa5b4a1b4)) = box19941_28_gram327_run0 := by decide +kernel

private def box19941_28_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram327_run0.bind (run row19941Orientation.signs 2 0x806486b3))).map Grid.toRows)
private def box19941_28_gram327_run32 : Option (Grid 12) := box19941_28_gram327_run32Rows.map Grid.ofRows
private theorem box19941_28_gram327_run32_eq : (box19941_28_gram327_run0.bind (run row19941Orientation.signs 2 0x806486b3)) = box19941_28_gram327_run32 := by decide +kernel

private theorem box19941_28_gram327_run : box19941_28_gram325_right.bind (run row19941Orientation.signs 34 0x806486b380b3b65364536052653250b140b1b671b3415341b03184b063b061b0b6a06370b730a630a0b460b4b043804343b140b1b671a051703164b043ba71baa5b4a1b4) = box19941_28_gram327_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x806486b380b3b65364536052653250b140b1b671b3415341b03184b063b061b0b6a06370b730a630a0b460b4b043804343b140b1b671a051703164b043ba71baa5b4a1b4 box19941_28_gram327_run0_eq (box19941_28_gram327_run32_eq)

def box19941_28_gram327 : Tree 12 := .close 34 0x806486b380b3b65364536052653250b140b1b671b3415341b03184b063b061b0b6a06370b730a630a0b460b4b043804343b140b1b671a051703164b043ba71baa5b4a1b4
private theorem box19941_28_gram327_checked : box19941_28_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram325_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram327_run (by decide +kernel)

def box19941_28_gram325 : Tree 12 := .split 58 0xb6a79076a25321536152a6326532b671978153419041b73021306320321043ba918487b381b3b073a2532153615260526532a3b150b1b3415341403184b0b73021306320321043bab07380732153a3b1b341a341534143ba87b3a653a5b1a3b14351b730632071baa1b4605254b150b140b1b051 4 11 (68233499468469) box19941_28_gram326 box19941_28_gram327
private theorem box19941_28_gram325_checked : box19941_28_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram324_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram325_run box19941_28_gram325_left_eq box19941_28_gram325_right_eq box19941_28_gram326_checked box19941_28_gram327_checked

private def box19941_28_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram324_right.bind (run row19941Orientation.signs 32 0xa632a261a35163b021306120321061bab6a721b5a675a5b3a2b3a263b753b653a653b25361535362b63265326032b0517531503121306320321021b5b253a25353622130321021b5b253b251a3412130321075ba2153a5b1b67143515341605254b150b1b731))).map Grid.toRows)
private def box19941_28_gram328_run0 : Option (Grid 12) := box19941_28_gram328_run0Rows.map Grid.ofRows
private theorem box19941_28_gram328_run0_eq : (box19941_28_gram324_right.bind (run row19941Orientation.signs 32 0xa632a261a35163b021306120321061bab6a721b5a675a5b3a2b3a263b753b653a653b25361535362b63265326032b0517531503121306320321021b5b253a25353622130321021b5b253b251a3412130321075ba2153a5b1b67143515341605254b150b1b731)) = box19941_28_gram328_run0 := by decide +kernel

private def box19941_28_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram328_run0.bind (run row19941Orientation.signs 19 0xa632a261a35163b021306120321061bab6a721b5a675a5b3a2b3a263b753b653a653b2536153))).map Grid.toRows)
private def box19941_28_gram328_run32 : Option (Grid 12) := box19941_28_gram328_run32Rows.map Grid.ofRows
private theorem box19941_28_gram328_run32_eq : (box19941_28_gram328_run0.bind (run row19941Orientation.signs 19 0xa632a261a35163b021306120321061bab6a721b5a675a5b3a2b3a263b753b653a653b2536153)) = box19941_28_gram328_run32 := by decide +kernel

private theorem box19941_28_gram328_run : box19941_28_gram324_right.bind (run row19941Orientation.signs 51 0xa632a261a35163b021306120321061bab6a721b5a675a5b3a2b3a263b753b653a653b25361535362b63265326032b0517531503121306320321021b5b253a25353622130321021b5b253b251a3412130321075ba2153a5b1b67143515341605254b150b1b731) = box19941_28_gram328_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xa632a261a35163b021306120321061bab6a721b5a675a5b3a2b3a263b753b653a653b25361535362b63265326032b0517531503121306320321021b5b253a25353622130321021b5b253b251a3412130321075ba2153a5b1b67143515341605254b150b1b731 box19941_28_gram328_run0_eq (box19941_28_gram328_run32_eq)

def box19941_28_gram328 : Tree 12 := .close 51 0xa632a261a35163b021306120321061bab6a721b5a675a5b3a2b3a263b753b653a653b25361535362b63265326032b0517531503121306320321021b5b253a25353622130321021b5b253b251a3412130321075ba2153a5b1b67143515341605254b150b1b731
private theorem box19941_28_gram328_checked : box19941_28_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram324_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram328_run (by decide +kernel)

def box19941_28_gram324 : Tree 12 := .split 8 0x653263206052b073703143ba71baa1b4 1 11 (90779292159760) box19941_28_gram325 box19941_28_gram328
private theorem box19941_28_gram324_checked : box19941_28_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram320_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram324_run box19941_28_gram324_left_eq box19941_28_gram324_right_eq box19941_28_gram325_checked box19941_28_gram328_checked

def box19941_28_gram320 : Tree 12 := .split 9 0x65716120605250b16571b073708187b381b3 4 11 (62597051295646) box19941_28_gram321 box19941_28_gram324
private theorem box19941_28_gram320_checked : box19941_28_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram308_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram320_run box19941_28_gram320_left_eq box19941_28_gram320_right_eq box19941_28_gram321_checked box19941_28_gram324_checked

def box19941_28_gram308 : Tree 12 := .split 6 0xa2b5a5b454b1b251b051b731 3 11 (-107688636678230) box19941_28_gram309 box19941_28_gram320
theorem box19941_28_gram308_checked : box19941_28_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram288_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram308_run box19941_28_gram308_left_eq box19941_28_gram308_right_eq box19941_28_gram309_checked box19941_28_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
