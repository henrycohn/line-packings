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
private theorem box19941_28_gram150_run : box19941_28_gram149_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram149_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram149_left

private def box19941_28_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram149_left 0 0 1 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram150_left : Option (Grid 12) := box19941_28_gram150_leftRows.map Grid.ofRows
private theorem box19941_28_gram150_left_eq : splitChild? row19941Orientation.signs box19941_28_gram149_left 0 0 1 11 (96415740332583) false = box19941_28_gram150_left := by decide +kernel

private def box19941_28_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram149_left 0 0 1 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram150_right : Option (Grid 12) := box19941_28_gram150_rightRows.map Grid.ofRows
private theorem box19941_28_gram150_right_eq : splitChild? row19941Orientation.signs box19941_28_gram149_left 0 0 1 11 (96415740332583) true = box19941_28_gram150_right := by decide +kernel

private def box19941_28_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram150_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_28_gram151_run0 : Option (Grid 12) := box19941_28_gram151_run0Rows.map Grid.ofRows
private theorem box19941_28_gram151_run0_eq : (box19941_28_gram150_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_28_gram151_run0 := by decide +kernel

private theorem box19941_28_gram151_run : box19941_28_gram150_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_28_gram151_run0 :=
  box19941_28_gram151_run0_eq

private def box19941_28_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram151_run0 0 0 4 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram151_left : Option (Grid 12) := box19941_28_gram151_leftRows.map Grid.ofRows
private theorem box19941_28_gram151_left_eq : splitChild? row19941Orientation.signs box19941_28_gram151_run0 0 0 4 11 (51324154950001) false = box19941_28_gram151_left := by decide +kernel

private def box19941_28_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram151_run0 0 0 4 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram151_right : Option (Grid 12) := box19941_28_gram151_rightRows.map Grid.ofRows
private theorem box19941_28_gram151_right_eq : splitChild? row19941Orientation.signs box19941_28_gram151_run0 0 0 4 11 (51324154950001) true = box19941_28_gram151_right := by decide +kernel

private def box19941_28_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram151_left.bind (run row19941Orientation.signs 2 0xa2b5a5b4))).map Grid.toRows)
private def box19941_28_gram152_run0 : Option (Grid 12) := box19941_28_gram152_run0Rows.map Grid.ofRows
private theorem box19941_28_gram152_run0_eq : (box19941_28_gram151_left.bind (run row19941Orientation.signs 2 0xa2b5a5b4)) = box19941_28_gram152_run0 := by decide +kernel

private theorem box19941_28_gram152_run : box19941_28_gram151_left.bind (run row19941Orientation.signs 2 0xa2b5a5b4) = box19941_28_gram152_run0 :=
  box19941_28_gram152_run0_eq

private def box19941_28_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram152_run0 0 0 1 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram152_left : Option (Grid 12) := box19941_28_gram152_leftRows.map Grid.ofRows
private theorem box19941_28_gram152_left_eq : splitChild? row19941Orientation.signs box19941_28_gram152_run0 0 0 1 11 (85142843986937) false = box19941_28_gram152_left := by decide +kernel

private def box19941_28_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram152_run0 0 0 1 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram152_right : Option (Grid 12) := box19941_28_gram152_rightRows.map Grid.ofRows
private theorem box19941_28_gram152_right_eq : splitChild? row19941Orientation.signs box19941_28_gram152_run0 0 0 1 11 (85142843986937) true = box19941_28_gram152_right := by decide +kernel

private def box19941_28_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram152_left.bind (run row19941Orientation.signs 11 0x708187b381b365b2b65243b1b671b251b341b731b031))).map Grid.toRows)
private def box19941_28_gram153_run0 : Option (Grid 12) := box19941_28_gram153_run0Rows.map Grid.ofRows
private theorem box19941_28_gram153_run0_eq : (box19941_28_gram152_left.bind (run row19941Orientation.signs 11 0x708187b381b365b2b65243b1b671b251b341b731b031)) = box19941_28_gram153_run0 := by decide +kernel

private theorem box19941_28_gram153_run : box19941_28_gram152_left.bind (run row19941Orientation.signs 11 0x708187b381b365b2b65243b1b671b251b341b731b031) = box19941_28_gram153_run0 :=
  box19941_28_gram153_run0_eq

private def box19941_28_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram153_run0 0 0 4 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram153_left : Option (Grid 12) := box19941_28_gram153_leftRows.map Grid.ofRows
private theorem box19941_28_gram153_left_eq : splitChild? row19941Orientation.signs box19941_28_gram153_run0 0 0 4 11 (40051258604355) false = box19941_28_gram153_left := by decide +kernel

private def box19941_28_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram153_run0 0 0 4 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram153_right : Option (Grid 12) := box19941_28_gram153_rightRows.map Grid.ofRows
private theorem box19941_28_gram153_right_eq : splitChild? row19941Orientation.signs box19941_28_gram153_run0 0 0 4 11 (40051258604355) true = box19941_28_gram153_right := by decide +kernel

private def box19941_28_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram153_left.bind (run row19941Orientation.signs 32 0x809480a3a043906260526532927190415041a031403184b02130321043ba63b860b491a4a974b674a8b3a1b3b7a397a374a372a371a3b0a3a2532153a043b341a3415341a531a031403164b074ba43baa9b4a3b4a1b4b07354b143b1))).map Grid.toRows)
private def box19941_28_gram154_run0 : Option (Grid 12) := box19941_28_gram154_run0Rows.map Grid.ofRows
private theorem box19941_28_gram154_run0_eq : (box19941_28_gram153_left.bind (run row19941Orientation.signs 32 0x809480a3a043906260526532927190415041a031403184b02130321043ba63b860b491a4a974b674a8b3a1b3b7a397a374a372a371a3b0a3a2532153a043b341a3415341a531a031403164b074ba43baa9b4a3b4a1b4b07354b143b1)) = box19941_28_gram154_run0 := by decide +kernel

private def box19941_28_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram154_run0.bind (run row19941Orientation.signs 14 0x809480a3a043906260526532927190415041a031403184b021303210))).map Grid.toRows)
private def box19941_28_gram154_run32 : Option (Grid 12) := box19941_28_gram154_run32Rows.map Grid.ofRows
private theorem box19941_28_gram154_run32_eq : (box19941_28_gram154_run0.bind (run row19941Orientation.signs 14 0x809480a3a043906260526532927190415041a031403184b021303210)) = box19941_28_gram154_run32 := by decide +kernel

private theorem box19941_28_gram154_run : box19941_28_gram153_left.bind (run row19941Orientation.signs 46 0x809480a3a043906260526532927190415041a031403184b02130321043ba63b860b491a4a974b674a8b3a1b3b7a397a374a372a371a3b0a3a2532153a043b341a3415341a531a031403164b074ba43baa9b4a3b4a1b4b07354b143b1) = box19941_28_gram154_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x809480a3a043906260526532927190415041a031403184b02130321043ba63b860b491a4a974b674a8b3a1b3b7a397a374a372a371a3b0a3a2532153a043b341a3415341a531a031403164b074ba43baa9b4a3b4a1b4b07354b143b1 box19941_28_gram154_run0_eq (box19941_28_gram154_run32_eq)

def box19941_28_gram154 : Tree 12 := .close 46 0x809480a3a043906260526532927190415041a031403184b02130321043ba63b860b491a4a974b674a8b3a1b3b7a397a374a372a371a3b0a3a2532153a043b341a3415341a531a031403164b074ba43baa9b4a3b4a1b4b07354b143b1
private theorem box19941_28_gram154_checked : box19941_28_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram154_run (by decide +kernel)

private def box19941_28_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram153_right.bind (run row19941Orientation.signs 32 0x60b42153b67161203210b6a7a63021306320321060b480a37183605250b1b671b6a784b064b0a630213063206120a0b460b4a8b387b381b380a371838173b0732153605250b1b671b341534161203210b6a7403164b0a63021306320321043baa0b460b4b07321536052653250b1b671a051b3415341403164b06320612043baa8b387b381b3b073605250b1b341a34143baa5b4a1b4b07354b1b341))).map Grid.toRows)
private def box19941_28_gram155_run0 : Option (Grid 12) := box19941_28_gram155_run0Rows.map Grid.ofRows
private theorem box19941_28_gram155_run0_eq : (box19941_28_gram153_right.bind (run row19941Orientation.signs 32 0x60b42153b67161203210b6a7a63021306320321060b480a37183605250b1b671b6a784b064b0a630213063206120a0b460b4a8b387b381b380a371838173b0732153605250b1b671b341534161203210b6a7403164b0a63021306320321043baa0b460b4b07321536052653250b1b671a051b3415341403164b06320612043baa8b387b381b3b073605250b1b341a34143baa5b4a1b4b07354b1b341)) = box19941_28_gram155_run0 := by decide +kernel

private def box19941_28_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram155_run0.bind (run row19941Orientation.signs 32 0x60b42153b67161203210b6a7a63021306320321060b480a37183605250b1b671b6a784b064b0a630213063206120a0b460b4a8b387b381b380a371838173b0732153605250b1b671b341534161203210b6a7403164b0a63021306320))).map Grid.toRows)
private def box19941_28_gram155_run32 : Option (Grid 12) := box19941_28_gram155_run32Rows.map Grid.ofRows
private theorem box19941_28_gram155_run32_eq : (box19941_28_gram155_run0.bind (run row19941Orientation.signs 32 0x60b42153b67161203210b6a7a63021306320321060b480a37183605250b1b671b6a784b064b0a630213063206120a0b460b4a8b387b381b380a371838173b0732153605250b1b671b341534161203210b6a7403164b0a63021306320)) = box19941_28_gram155_run32 := by decide +kernel

private def box19941_28_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram155_run32.bind (run row19941Orientation.signs 14 0x60b42153b67161203210b6a7a63021306320321060b480a371836052))).map Grid.toRows)
private def box19941_28_gram155_run64 : Option (Grid 12) := box19941_28_gram155_run64Rows.map Grid.ofRows
private theorem box19941_28_gram155_run64_eq : (box19941_28_gram155_run32.bind (run row19941Orientation.signs 14 0x60b42153b67161203210b6a7a63021306320321060b480a371836052)) = box19941_28_gram155_run64 := by decide +kernel

private theorem box19941_28_gram155_run : box19941_28_gram153_right.bind (run row19941Orientation.signs 78 0x60b42153b67161203210b6a7a63021306320321060b480a37183605250b1b671b6a784b064b0a630213063206120a0b460b4a8b387b381b380a371838173b0732153605250b1b671b341534161203210b6a7403164b0a63021306320321043baa0b460b4b07321536052653250b1b671a051b3415341403164b06320612043baa8b387b381b3b073605250b1b341a34143baa5b4a1b4b07354b1b341) = box19941_28_gram155_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x60b42153b67161203210b6a7a63021306320321060b480a37183605250b1b671b6a784b064b0a630213063206120a0b460b4a8b387b381b380a371838173b0732153605250b1b671b341534161203210b6a7403164b0a63021306320321043baa0b460b4b07321536052653250b1b671a051b3415341403164b06320612043baa8b387b381b3b073605250b1b341a34143baa5b4a1b4b07354b1b341 box19941_28_gram155_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x60b42153b67161203210b6a7a63021306320321060b480a37183605250b1b671b6a784b064b0a630213063206120a0b460b4a8b387b381b380a371838173b0732153605250b1b671b341534161203210b6a7403164b0a63021306320 box19941_28_gram155_run32_eq (box19941_28_gram155_run64_eq))

private def box19941_28_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram155_run64 0 0 3 11 (-125154429402007) false).map Grid.toRows)
private def box19941_28_gram155_left : Option (Grid 12) := box19941_28_gram155_leftRows.map Grid.ofRows
private theorem box19941_28_gram155_left_eq : splitChild? row19941Orientation.signs box19941_28_gram155_run64 0 0 3 11 (-125154429402007) false = box19941_28_gram155_left := by decide +kernel

private def box19941_28_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram155_run64 0 0 3 11 (-125154429402007) true).map Grid.toRows)
private def box19941_28_gram155_right : Option (Grid 12) := box19941_28_gram155_rightRows.map Grid.ofRows
private theorem box19941_28_gram155_right_eq : splitChild? row19941Orientation.signs box19941_28_gram155_run64 0 0 3 11 (-125154429402007) true = box19941_28_gram155_right := by decide +kernel

private def box19941_28_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram155_left.bind (run row19941Orientation.signs 32 0x6153536261526532536163b032a02130321063a761b4a0b3b0a3a263a063a653a2532153536261526052653250b1b341a341534164b063b0b6302130321043bab6a7b073a6532153a0436532a3b163b153b143b1b671b731b031213061203210))).map Grid.toRows)
private def box19941_28_gram156_run0 : Option (Grid 12) := box19941_28_gram156_run0Rows.map Grid.ofRows
private theorem box19941_28_gram156_run0_eq : (box19941_28_gram155_left.bind (run row19941Orientation.signs 32 0x6153536261526532536163b032a02130321063a761b4a0b3b0a3a263a063a653a2532153536261526052653250b1b341a341534164b063b0b6302130321043bab6a7b073a6532153a0436532a3b163b153b143b1b671b731b031213061203210)) = box19941_28_gram156_run0 := by decide +kernel

private def box19941_28_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram156_run0.bind (run row19941Orientation.signs 16 0x6153536261526532536163b032a02130321063a761b4a0b3b0a3a263a063a653))).map Grid.toRows)
private def box19941_28_gram156_run32 : Option (Grid 12) := box19941_28_gram156_run32Rows.map Grid.ofRows
private theorem box19941_28_gram156_run32_eq : (box19941_28_gram156_run0.bind (run row19941Orientation.signs 16 0x6153536261526532536163b032a02130321063a761b4a0b3b0a3a263a063a653)) = box19941_28_gram156_run32 := by decide +kernel

private theorem box19941_28_gram156_run : box19941_28_gram155_left.bind (run row19941Orientation.signs 48 0x6153536261526532536163b032a02130321063a761b4a0b3b0a3a263a063a653a2532153536261526052653250b1b341a341534164b063b0b6302130321043bab6a7b073a6532153a0436532a3b163b153b143b1b671b731b031213061203210) = box19941_28_gram156_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x6153536261526532536163b032a02130321063a761b4a0b3b0a3a263a063a653a2532153536261526052653250b1b341a341534164b063b0b6302130321043bab6a7b073a6532153a0436532a3b163b153b143b1b671b731b031213061203210 box19941_28_gram156_run0_eq (box19941_28_gram156_run32_eq)

def box19941_28_gram156 : Tree 12 := .close 48 0x6153536261526532536163b032a02130321063a761b4a0b3b0a3a263a063a653a2532153536261526052653250b1b341a341534164b063b0b6302130321043bab6a7b073a6532153a0436532a3b163b153b143b1b671b731b031213061203210
private theorem box19941_28_gram156_checked : box19941_28_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram156_run (by decide +kernel)

private def box19941_28_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram155_right.bind (run row19941Orientation.signs 32 0x80949062923193b0b980b9402130321093b891b460b42153906292b1b671b25184b0b9806180b94021303210b26560b48694918480a321539062653263b192b1b671b251a05184b064b0b980b940213061203210b6a79076b265a0b460b49184908480a37183817321536052653263b150b19781b67153419041403184b0a63021306120321043ba60b49184a8b387b381b370b3b073))).map Grid.toRows)
private def box19941_28_gram157_run0 : Option (Grid 12) := box19941_28_gram157_run0Rows.map Grid.ofRows
private theorem box19941_28_gram157_run0_eq : (box19941_28_gram155_right.bind (run row19941Orientation.signs 32 0x80949062923193b0b980b9402130321093b891b460b42153906292b1b671b25184b0b9806180b94021303210b26560b48694918480a321539062653263b192b1b671b251a05184b064b0b980b940213061203210b6a79076b265a0b460b49184908480a37183817321536052653263b150b19781b67153419041403184b0a63021306120321043ba60b49184a8b387b381b370b3b073)) = box19941_28_gram157_run0 := by decide +kernel

private def box19941_28_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram157_run0.bind (run row19941Orientation.signs 32 0x80949062923193b0b980b9402130321093b891b460b42153906292b1b671b25184b0b9806180b94021303210b26560b48694918480a321539062653263b192b1b671b251a05184b064b0b980b940213061203210b6a7))).map Grid.toRows)
private def box19941_28_gram157_run32 : Option (Grid 12) := box19941_28_gram157_run32Rows.map Grid.ofRows
private theorem box19941_28_gram157_run32_eq : (box19941_28_gram157_run0.bind (run row19941Orientation.signs 32 0x80949062923193b0b980b9402130321093b891b460b42153906292b1b671b25184b0b9806180b94021303210b26560b48694918480a321539062653263b192b1b671b251a05184b064b0b980b940213061203210b6a7)) = box19941_28_gram157_run32 := by decide +kernel

private def box19941_28_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram157_run32.bind (run row19941Orientation.signs 11 0x80949062923193b0b980b9402130321093b891b460b4))).map Grid.toRows)
private def box19941_28_gram157_run64 : Option (Grid 12) := box19941_28_gram157_run64Rows.map Grid.ofRows
private theorem box19941_28_gram157_run64_eq : (box19941_28_gram157_run32.bind (run row19941Orientation.signs 11 0x80949062923193b0b980b9402130321093b891b460b4)) = box19941_28_gram157_run64 := by decide +kernel

private theorem box19941_28_gram157_run : box19941_28_gram155_right.bind (run row19941Orientation.signs 75 0x80949062923193b0b980b9402130321093b891b460b42153906292b1b671b25184b0b9806180b94021303210b26560b48694918480a321539062653263b192b1b671b251a05184b064b0b980b940213061203210b6a79076b265a0b460b49184908480a37183817321536052653263b150b19781b67153419041403184b0a63021306120321043ba60b49184a8b387b381b370b3b073) = box19941_28_gram157_run64 :=
  run_from_eq row19941Orientation.signs 32 43 0x80949062923193b0b980b9402130321093b891b460b42153906292b1b671b25184b0b9806180b94021303210b26560b48694918480a321539062653263b192b1b671b251a05184b064b0b980b940213061203210b6a79076b265a0b460b49184908480a37183817321536052653263b150b19781b67153419041403184b0a63021306120321043ba60b49184a8b387b381b370b3b073 box19941_28_gram157_run0_eq (run_from_eq row19941Orientation.signs 32 11 0x80949062923193b0b980b9402130321093b891b460b42153906292b1b671b25184b0b9806180b94021303210b26560b48694918480a321539062653263b192b1b671b251a05184b064b0b980b940213061203210b6a7 box19941_28_gram157_run32_eq (box19941_28_gram157_run64_eq))

def box19941_28_gram157 : Tree 12 := .close 75 0x80949062923193b0b980b9402130321093b891b460b42153906292b1b671b25184b0b9806180b94021303210b26560b48694918480a321539062653263b192b1b671b251a05184b064b0b980b940213061203210b6a79076b265a0b460b49184908480a37183817321536052653263b150b19781b67153419041403184b0a63021306120321043ba60b49184a8b387b381b370b3b073
private theorem box19941_28_gram157_checked : box19941_28_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram157_run (by decide +kernel)

def box19941_28_gram155 : Tree 12 := .split 78 0x60b42153b67161203210b6a7a63021306320321060b480a37183605250b1b671b6a784b064b0a630213063206120a0b460b4a8b387b381b380a371838173b0732153605250b1b671b341534161203210b6a7403164b0a63021306320321043baa0b460b4b07321536052653250b1b671a051b3415341403164b06320612043baa8b387b381b3b073605250b1b341a34143baa5b4a1b4b07354b1b341 3 11 (-125154429402007) box19941_28_gram156 box19941_28_gram157
private theorem box19941_28_gram155_checked : box19941_28_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram155_run box19941_28_gram155_left_eq box19941_28_gram155_right_eq box19941_28_gram156_checked box19941_28_gram157_checked

def box19941_28_gram153 : Tree 12 := .split 11 0x708187b381b365b2b65243b1b671b251b341b731b031 4 11 (40051258604355) box19941_28_gram154 box19941_28_gram155
private theorem box19941_28_gram153_checked : box19941_28_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram153_run box19941_28_gram153_left_eq box19941_28_gram153_right_eq box19941_28_gram154_checked box19941_28_gram155_checked

private def box19941_28_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram152_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram158_run0 : Option (Grid 12) := box19941_28_gram158_run0Rows.map Grid.ofRows
private theorem box19941_28_gram158_run0_eq : (box19941_28_gram152_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram158_run0 := by decide +kernel

private theorem box19941_28_gram158_run : box19941_28_gram152_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram158_run0 :=
  box19941_28_gram158_run0_eq

def box19941_28_gram158 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram158_checked : box19941_28_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram158_run (by decide +kernel)

def box19941_28_gram152 : Tree 12 := .split 2 0xa2b5a5b4 1 11 (85142843986937) box19941_28_gram153 box19941_28_gram158
private theorem box19941_28_gram152_checked : box19941_28_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram151_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram152_run box19941_28_gram152_left_eq box19941_28_gram152_right_eq box19941_28_gram153_checked box19941_28_gram158_checked

private def box19941_28_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram151_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341))).map Grid.toRows)
private def box19941_28_gram159_run0 : Option (Grid 12) := box19941_28_gram159_run0Rows.map Grid.ofRows
private theorem box19941_28_gram159_run0_eq : (box19941_28_gram151_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341)) = box19941_28_gram159_run0 := by decide +kernel

private theorem box19941_28_gram159_run : box19941_28_gram151_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341) = box19941_28_gram159_run0 :=
  box19941_28_gram159_run0_eq

private def box19941_28_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram159_run0 0 0 1 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram159_left : Option (Grid 12) := box19941_28_gram159_leftRows.map Grid.ofRows
private theorem box19941_28_gram159_left_eq : splitChild? row19941Orientation.signs box19941_28_gram159_run0 0 0 1 11 (85142843986937) false = box19941_28_gram159_left := by decide +kernel

private def box19941_28_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram159_run0 0 0 1 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram159_right : Option (Grid 12) := box19941_28_gram159_rightRows.map Grid.ofRows
private theorem box19941_28_gram159_right_eq : splitChild? row19941Orientation.signs box19941_28_gram159_run0 0 0 1 11 (85142843986937) true = box19941_28_gram159_right := by decide +kernel

private def box19941_28_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram159_left.bind (run row19941Orientation.signs 7 0xb07365b2b652b671b251b731b031))).map Grid.toRows)
private def box19941_28_gram160_run0 : Option (Grid 12) := box19941_28_gram160_run0Rows.map Grid.ofRows
private theorem box19941_28_gram160_run0_eq : (box19941_28_gram159_left.bind (run row19941Orientation.signs 7 0xb07365b2b652b671b251b731b031)) = box19941_28_gram160_run0 := by decide +kernel

private theorem box19941_28_gram160_run : box19941_28_gram159_left.bind (run row19941Orientation.signs 7 0xb07365b2b652b671b251b731b031) = box19941_28_gram160_run0 :=
  box19941_28_gram160_run0_eq

private def box19941_28_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram160_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram160_left : Option (Grid 12) := box19941_28_gram160_leftRows.map Grid.ofRows
private theorem box19941_28_gram160_left_eq : splitChild? row19941Orientation.signs box19941_28_gram160_run0 0 0 4 11 (62597051295646) false = box19941_28_gram160_left := by decide +kernel

private def box19941_28_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram160_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram160_right : Option (Grid 12) := box19941_28_gram160_rightRows.map Grid.ofRows
private theorem box19941_28_gram160_right_eq : splitChild? row19941Orientation.signs box19941_28_gram160_run0 0 0 4 11 (62597051295646) true = box19941_28_gram160_right := by decide +kernel

private def box19941_28_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram160_left.bind (run row19941Orientation.signs 18 0x65326320605250b1b341703184b043ba71baa5b4a1b461b4b07364b154b143b140b1b341))).map Grid.toRows)
private def box19941_28_gram161_run0 : Option (Grid 12) := box19941_28_gram161_run0Rows.map Grid.ofRows
private theorem box19941_28_gram161_run0_eq : (box19941_28_gram160_left.bind (run row19941Orientation.signs 18 0x65326320605250b1b341703184b043ba71baa5b4a1b461b4b07364b154b143b140b1b341)) = box19941_28_gram161_run0 := by decide +kernel

private theorem box19941_28_gram161_run : box19941_28_gram160_left.bind (run row19941Orientation.signs 18 0x65326320605250b1b341703184b043ba71baa5b4a1b461b4b07364b154b143b140b1b341) = box19941_28_gram161_run0 :=
  box19941_28_gram161_run0_eq

private def box19941_28_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram161_run0 0 0 3 11 (-124673430620787) false).map Grid.toRows)
private def box19941_28_gram161_left : Option (Grid 12) := box19941_28_gram161_leftRows.map Grid.ofRows
private theorem box19941_28_gram161_left_eq : splitChild? row19941Orientation.signs box19941_28_gram161_run0 0 0 3 11 (-124673430620787) false = box19941_28_gram161_left := by decide +kernel

private def box19941_28_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram161_run0 0 0 3 11 (-124673430620787) true).map Grid.toRows)
private def box19941_28_gram161_right : Option (Grid 12) := box19941_28_gram161_rightRows.map Grid.ofRows
private theorem box19941_28_gram161_right_eq : splitChild? row19941Orientation.signs box19941_28_gram161_run0 0 0 3 11 (-124673430620787) true = box19941_28_gram161_right := by decide +kernel

private def box19941_28_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram161_left.bind (run row19941Orientation.signs 32 0x80949062605292b150b1403184b0b980b9402130321043ba9076b26560b49174b07380732153605250b19781b671b341a34190414031612074ba43bab6a760b4918487b381b370b3b073a6b164b1a3b153b143b1b671b731b0316120))).map Grid.toRows)
private def box19941_28_gram162_run0 : Option (Grid 12) := box19941_28_gram162_run0Rows.map Grid.ofRows
private theorem box19941_28_gram162_run0_eq : (box19941_28_gram161_left.bind (run row19941Orientation.signs 32 0x80949062605292b150b1403184b0b980b9402130321043ba9076b26560b49174b07380732153605250b19781b671b341a34190414031612074ba43bab6a760b4918487b381b370b3b073a6b164b1a3b153b143b1b671b731b0316120)) = box19941_28_gram162_run0 := by decide +kernel

private def box19941_28_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram162_run0.bind (run row19941Orientation.signs 14 0x80949062605292b150b1403184b0b980b9402130321043ba9076b265))).map Grid.toRows)
private def box19941_28_gram162_run32 : Option (Grid 12) := box19941_28_gram162_run32Rows.map Grid.ofRows
private theorem box19941_28_gram162_run32_eq : (box19941_28_gram162_run0.bind (run row19941Orientation.signs 14 0x80949062605292b150b1403184b0b980b9402130321043ba9076b265)) = box19941_28_gram162_run32 := by decide +kernel

private theorem box19941_28_gram162_run : box19941_28_gram161_left.bind (run row19941Orientation.signs 46 0x80949062605292b150b1403184b0b980b9402130321043ba9076b26560b49174b07380732153605250b19781b671b341a34190414031612074ba43bab6a760b4918487b381b370b3b073a6b164b1a3b153b143b1b671b731b0316120) = box19941_28_gram162_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x80949062605292b150b1403184b0b980b9402130321043ba9076b26560b49174b07380732153605250b19781b671b341a34190414031612074ba43bab6a760b4918487b381b370b3b073a6b164b1a3b153b143b1b671b731b0316120 box19941_28_gram162_run0_eq (box19941_28_gram162_run32_eq)

def box19941_28_gram162 : Tree 12 := .close 46 0x80949062605292b150b1403184b0b980b9402130321043ba9076b26560b49174b07380732153605250b19781b671b341a34190414031612074ba43bab6a760b4918487b381b370b3b073a6b164b1a3b153b143b1b671b731b0316120
private theorem box19941_28_gram162_checked : box19941_28_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram161_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram162_run (by decide +kernel)

private def box19941_28_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram161_right.bind (run row19941Orientation.signs 20 0xb6a7612097819041a63060b49184a05184b0632081738073605250b140b187b381b370b3b073a3b1))).map Grid.toRows)
private def box19941_28_gram163_run0 : Option (Grid 12) := box19941_28_gram163_run0Rows.map Grid.ofRows
private theorem box19941_28_gram163_run0_eq : (box19941_28_gram161_right.bind (run row19941Orientation.signs 20 0xb6a7612097819041a63060b49184a05184b0632081738073605250b140b187b381b370b3b073a3b1)) = box19941_28_gram163_run0 := by decide +kernel

private theorem box19941_28_gram163_run : box19941_28_gram161_right.bind (run row19941Orientation.signs 20 0xb6a7612097819041a63060b49184a05184b0632081738073605250b140b187b381b370b3b073a3b1) = box19941_28_gram163_run0 :=
  box19941_28_gram163_run0_eq

private def box19941_28_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram163_run0 0 0 1 11 (79506395814114) false).map Grid.toRows)
private def box19941_28_gram163_left : Option (Grid 12) := box19941_28_gram163_leftRows.map Grid.ofRows
private theorem box19941_28_gram163_left_eq : splitChild? row19941Orientation.signs box19941_28_gram163_run0 0 0 1 11 (79506395814114) false = box19941_28_gram163_left := by decide +kernel

private def box19941_28_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram163_run0 0 0 1 11 (79506395814114) true).map Grid.toRows)
private def box19941_28_gram163_right : Option (Grid 12) := box19941_28_gram163_rightRows.map Grid.ofRows
private theorem box19941_28_gram163_right_eq : splitChild? row19941Orientation.signs box19941_28_gram163_run0 0 0 1 11 (79506395814114) true = box19941_28_gram163_right := by decide +kernel

private def box19941_28_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram163_left.bind (run row19941Orientation.signs 32 0x40988094906292b1b980b940b26560b491849062653263b192b1b67184b0b9806180b940b6a79076b26560b48694918490848173807365329781b6719041703184b064b0a6306320612071baa1b460b4605264b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_28_gram164_run0 : Option (Grid 12) := box19941_28_gram164_run0Rows.map Grid.ofRows
private theorem box19941_28_gram164_run0_eq : (box19941_28_gram163_left.bind (run row19941Orientation.signs 32 0x40988094906292b1b980b940b26560b491849062653263b192b1b67184b0b9806180b940b6a79076b26560b48694918490848173807365329781b6719041703184b064b0a6306320612071baa1b460b4605264b150b140b1b671b251b731b031)) = box19941_28_gram164_run0 := by decide +kernel

private def box19941_28_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram164_run0.bind (run row19941Orientation.signs 16 0x40988094906292b1b980b940b26560b491849062653263b192b1b67184b0b980))).map Grid.toRows)
private def box19941_28_gram164_run32 : Option (Grid 12) := box19941_28_gram164_run32Rows.map Grid.ofRows
private theorem box19941_28_gram164_run32_eq : (box19941_28_gram164_run0.bind (run row19941Orientation.signs 16 0x40988094906292b1b980b940b26560b491849062653263b192b1b67184b0b980)) = box19941_28_gram164_run32 := by decide +kernel

private theorem box19941_28_gram164_run : box19941_28_gram163_left.bind (run row19941Orientation.signs 48 0x40988094906292b1b980b940b26560b491849062653263b192b1b67184b0b9806180b940b6a79076b26560b48694918490848173807365329781b6719041703184b064b0a6306320612071baa1b460b4605264b150b140b1b671b251b731b031) = box19941_28_gram164_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x40988094906292b1b980b940b26560b491849062653263b192b1b67184b0b9806180b940b6a79076b26560b48694918490848173807365329781b6719041703184b064b0a6306320612071baa1b460b4605264b150b140b1b671b251b731b031 box19941_28_gram164_run0_eq (box19941_28_gram164_run32_eq)

def box19941_28_gram164 : Tree 12 := .close 48 0x40988094906292b1b980b940b26560b491849062653263b192b1b67184b0b9806180b940b6a79076b26560b48694918490848173807365329781b6719041703184b064b0a6306320612071baa1b460b4605264b150b140b1b671b251b731b031
private theorem box19941_28_gram164_checked : box19941_28_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram164_run (by decide +kernel)

private def box19941_28_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram163_right.bind (run row19941Orientation.signs 30 0x80948073906292b1b981403184b0b980b9402130321043ba9076b26560b4918487b381b380b370b32153605264b153b143b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram165_run0 : Option (Grid 12) := box19941_28_gram165_run0Rows.map Grid.ofRows
private theorem box19941_28_gram165_run0_eq : (box19941_28_gram163_right.bind (run row19941Orientation.signs 30 0x80948073906292b1b981403184b0b980b9402130321043ba9076b26560b4918487b381b380b370b32153605264b153b143b150b140b1b671b731b031)) = box19941_28_gram165_run0 := by decide +kernel

private theorem box19941_28_gram165_run : box19941_28_gram163_right.bind (run row19941Orientation.signs 30 0x80948073906292b1b981403184b0b980b9402130321043ba9076b26560b4918487b381b380b370b32153605264b153b143b150b140b1b671b731b031) = box19941_28_gram165_run0 :=
  box19941_28_gram165_run0_eq

def box19941_28_gram165 : Tree 12 := .close 30 0x80948073906292b1b981403184b0b980b9402130321043ba9076b26560b4918487b381b380b370b32153605264b153b143b150b140b1b671b731b031
private theorem box19941_28_gram165_checked : box19941_28_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram163_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram165_run (by decide +kernel)

def box19941_28_gram163 : Tree 12 := .split 20 0xb6a7612097819041a63060b49184a05184b0632081738073605250b140b187b381b370b3b073a3b1 1 11 (79506395814114) box19941_28_gram164 box19941_28_gram165
private theorem box19941_28_gram163_checked : box19941_28_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram161_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram163_run box19941_28_gram163_left_eq box19941_28_gram163_right_eq box19941_28_gram164_checked box19941_28_gram165_checked

def box19941_28_gram161 : Tree 12 := .split 18 0x65326320605250b1b341703184b043ba71baa5b4a1b461b4b07364b154b143b140b1b341 3 11 (-124673430620787) box19941_28_gram162 box19941_28_gram163
private theorem box19941_28_gram161_checked : box19941_28_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram160_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram161_run box19941_28_gram161_left_eq box19941_28_gram161_right_eq box19941_28_gram162_checked box19941_28_gram163_checked

private def box19941_28_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram160_right.bind (run row19941Orientation.signs 10 0xb6a7a67464b1703174ba71baa1b461b464b140b1))).map Grid.toRows)
private def box19941_28_gram166_run0 : Option (Grid 12) := box19941_28_gram166_run0Rows.map Grid.ofRows
private theorem box19941_28_gram166_run0_eq : (box19941_28_gram160_right.bind (run row19941Orientation.signs 10 0xb6a7a67464b1703174ba71baa1b461b464b140b1)) = box19941_28_gram166_run0 := by decide +kernel

private theorem box19941_28_gram166_run : box19941_28_gram160_right.bind (run row19941Orientation.signs 10 0xb6a7a67464b1703174ba71baa1b461b464b140b1) = box19941_28_gram166_run0 :=
  box19941_28_gram166_run0_eq

private def box19941_28_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram166_run0 0 0 3 11 (-127279923094447) false).map Grid.toRows)
private def box19941_28_gram166_left : Option (Grid 12) := box19941_28_gram166_leftRows.map Grid.ofRows
private theorem box19941_28_gram166_left_eq : splitChild? row19941Orientation.signs box19941_28_gram166_run0 0 0 3 11 (-127279923094447) false = box19941_28_gram166_left := by decide +kernel

private def box19941_28_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram166_run0 0 0 3 11 (-127279923094447) true).map Grid.toRows)
private def box19941_28_gram166_right : Option (Grid 12) := box19941_28_gram166_rightRows.map Grid.ofRows
private theorem box19941_28_gram166_right_eq : splitChild? row19941Orientation.signs box19941_28_gram166_run0 0 0 3 11 (-127279923094447) true = box19941_28_gram166_right := by decide +kernel

private def box19941_28_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram166_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram167_run0 : Option (Grid 12) := box19941_28_gram167_run0Rows.map Grid.ofRows
private theorem box19941_28_gram167_run0_eq : (box19941_28_gram166_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram167_run0 := by decide +kernel

private theorem box19941_28_gram167_run : box19941_28_gram166_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram167_run0 :=
  box19941_28_gram167_run0_eq

def box19941_28_gram167 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram167_checked : box19941_28_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram166_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram167_run (by decide +kernel)

private def box19941_28_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram166_right.bind (run row19941Orientation.signs 24 0xb6a760b4a67464b1b6716120b6a761b460b4a674817380736052653264b150b140b1637061b460b487b381b3b073b671))).map Grid.toRows)
private def box19941_28_gram168_run0 : Option (Grid 12) := box19941_28_gram168_run0Rows.map Grid.ofRows
private theorem box19941_28_gram168_run0_eq : (box19941_28_gram166_right.bind (run row19941Orientation.signs 24 0xb6a760b4a67464b1b6716120b6a761b460b4a674817380736052653264b150b140b1637061b460b487b381b3b073b671)) = box19941_28_gram168_run0 := by decide +kernel

private theorem box19941_28_gram168_run : box19941_28_gram166_right.bind (run row19941Orientation.signs 24 0xb6a760b4a67464b1b6716120b6a761b460b4a674817380736052653264b150b140b1637061b460b487b381b3b073b671) = box19941_28_gram168_run0 :=
  box19941_28_gram168_run0_eq

private def box19941_28_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram168_run0 0 0 4 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram168_left : Option (Grid 12) := box19941_28_gram168_leftRows.map Grid.ofRows
private theorem box19941_28_gram168_left_eq : splitChild? row19941Orientation.signs box19941_28_gram168_run0 0 0 4 11 (68233499468469) false = box19941_28_gram168_left := by decide +kernel

private def box19941_28_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram168_run0 0 0 4 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram168_right : Option (Grid 12) := box19941_28_gram168_rightRows.map Grid.ofRows
private theorem box19941_28_gram168_right_eq : splitChild? row19941Orientation.signs box19941_28_gram168_run0 0 0 4 11 (68233499468469) true = box19941_28_gram168_right := by decide +kernel

private def box19941_28_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram168_left.bind (run row19941Orientation.signs 32 0xb0848490906292b1b980b940b26560b49174b6549062653264b1927197616370723061b460b4908491746152653264b19781b67190417031637071baa1b461b460b491846152653254b140b184b06370))).map Grid.toRows)
private def box19941_28_gram169_run0 : Option (Grid 12) := box19941_28_gram169_run0Rows.map Grid.ofRows
private theorem box19941_28_gram169_run0_eq : (box19941_28_gram168_left.bind (run row19941Orientation.signs 32 0xb0848490906292b1b980b940b26560b49174b6549062653264b1927197616370723061b460b4908491746152653264b19781b67190417031637071baa1b461b460b491846152653254b140b184b06370)) = box19941_28_gram169_run0 := by decide +kernel

private def box19941_28_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram169_run0.bind (run row19941Orientation.signs 8 0xb0848490906292b1b980b940b26560b4))).map Grid.toRows)
private def box19941_28_gram169_run32 : Option (Grid 12) := box19941_28_gram169_run32Rows.map Grid.ofRows
private theorem box19941_28_gram169_run32_eq : (box19941_28_gram169_run0.bind (run row19941Orientation.signs 8 0xb0848490906292b1b980b940b26560b4)) = box19941_28_gram169_run32 := by decide +kernel

private theorem box19941_28_gram169_run : box19941_28_gram168_left.bind (run row19941Orientation.signs 40 0xb0848490906292b1b980b940b26560b49174b6549062653264b1927197616370723061b460b4908491746152653264b19781b67190417031637071baa1b461b460b491846152653254b140b184b06370) = box19941_28_gram169_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xb0848490906292b1b980b940b26560b49174b6549062653264b1927197616370723061b460b4908491746152653264b19781b67190417031637071baa1b461b460b491846152653254b140b184b06370 box19941_28_gram169_run0_eq (box19941_28_gram169_run32_eq)

def box19941_28_gram169 : Tree 12 := .close 40 0xb0848490906292b1b980b940b26560b49174b6549062653264b1927197616370723061b460b4908491746152653264b19781b67190417031637071baa1b461b460b491846152653254b140b184b06370
private theorem box19941_28_gram169_checked : box19941_28_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram168_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram169_run (by decide +kernel)

private def box19941_28_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram168_right.bind (run row19941Orientation.signs 30 0x409880948073906292719761726184b0617061b460b4b674917487b3b07364b1b7a174a19781703174ba71baa1b461b491846152653240b184b06370))).map Grid.toRows)
private def box19941_28_gram170_run0 : Option (Grid 12) := box19941_28_gram170_run0Rows.map Grid.ofRows
private theorem box19941_28_gram170_run0_eq : (box19941_28_gram168_right.bind (run row19941Orientation.signs 30 0x409880948073906292719761726184b0617061b460b4b674917487b3b07364b1b7a174a19781703174ba71baa1b461b491846152653240b184b06370)) = box19941_28_gram170_run0 := by decide +kernel

private theorem box19941_28_gram170_run : box19941_28_gram168_right.bind (run row19941Orientation.signs 30 0x409880948073906292719761726184b0617061b460b4b674917487b3b07364b1b7a174a19781703174ba71baa1b461b491846152653240b184b06370) = box19941_28_gram170_run0 :=
  box19941_28_gram170_run0_eq

def box19941_28_gram170 : Tree 12 := .close 30 0x409880948073906292719761726184b0617061b460b4b674917487b3b07364b1b7a174a19781703174ba71baa1b461b491846152653240b184b06370
private theorem box19941_28_gram170_checked : box19941_28_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram168_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram170_run (by decide +kernel)

def box19941_28_gram168 : Tree 12 := .split 24 0xb6a760b4a67464b1b6716120b6a761b460b4a674817380736052653264b150b140b1637061b460b487b381b3b073b671 4 11 (68233499468469) box19941_28_gram169 box19941_28_gram170
private theorem box19941_28_gram168_checked : box19941_28_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram166_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram168_run box19941_28_gram168_left_eq box19941_28_gram168_right_eq box19941_28_gram169_checked box19941_28_gram170_checked

def box19941_28_gram166 : Tree 12 := .split 10 0xb6a7a67464b1703174ba71baa1b461b464b140b1 3 11 (-127279923094447) box19941_28_gram167 box19941_28_gram168
private theorem box19941_28_gram166_checked : box19941_28_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram160_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram166_run box19941_28_gram166_left_eq box19941_28_gram166_right_eq box19941_28_gram167_checked box19941_28_gram168_checked

def box19941_28_gram160 : Tree 12 := .split 7 0xb07365b2b652b671b251b731b031 4 11 (62597051295646) box19941_28_gram161 box19941_28_gram166
private theorem box19941_28_gram160_checked : box19941_28_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram159_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram160_run box19941_28_gram160_left_eq box19941_28_gram160_right_eq box19941_28_gram161_checked box19941_28_gram166_checked

private def box19941_28_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram159_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram171_run0 : Option (Grid 12) := box19941_28_gram171_run0Rows.map Grid.ofRows
private theorem box19941_28_gram171_run0_eq : (box19941_28_gram159_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram171_run0 := by decide +kernel

private theorem box19941_28_gram171_run : box19941_28_gram159_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram171_run0 :=
  box19941_28_gram171_run0_eq

def box19941_28_gram171 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram171_checked : box19941_28_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram171_run (by decide +kernel)

def box19941_28_gram159 : Tree 12 := .split 4 0x708187b381b3b341 1 11 (85142843986937) box19941_28_gram160 box19941_28_gram171
private theorem box19941_28_gram159_checked : box19941_28_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram151_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram159_run box19941_28_gram159_left_eq box19941_28_gram159_right_eq box19941_28_gram160_checked box19941_28_gram171_checked

def box19941_28_gram151 : Tree 12 := .split 1 0xb251 4 11 (51324154950001) box19941_28_gram152 box19941_28_gram159
private theorem box19941_28_gram151_checked : box19941_28_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram150_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram151_run box19941_28_gram151_left_eq box19941_28_gram151_right_eq box19941_28_gram152_checked box19941_28_gram159_checked

private def box19941_28_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram150_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram172_run0 : Option (Grid 12) := box19941_28_gram172_run0Rows.map Grid.ofRows
private theorem box19941_28_gram172_run0_eq : (box19941_28_gram150_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram172_run0 := by decide +kernel

private theorem box19941_28_gram172_run : box19941_28_gram150_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram172_run0 :=
  box19941_28_gram172_run0_eq

def box19941_28_gram172 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram172_checked : box19941_28_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram172_run (by decide +kernel)

def box19941_28_gram150 : Tree 12 := .split 0 0x0 1 11 (96415740332583) box19941_28_gram151 box19941_28_gram172
theorem box19941_28_gram150_checked : box19941_28_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram149_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram150_run box19941_28_gram150_left_eq box19941_28_gram150_right_eq box19941_28_gram151_checked box19941_28_gram172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
