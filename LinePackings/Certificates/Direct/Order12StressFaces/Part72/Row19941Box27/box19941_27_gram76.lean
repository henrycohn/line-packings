module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram58_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_27_gram76_run0 : Option (Grid 12) := box19941_27_gram76_run0Rows.map Grid.ofRows
private theorem box19941_27_gram76_run0_eq : (box19941_27_gram58_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram76_run0 := by decide +kernel

private theorem box19941_27_gram76_run : box19941_27_gram58_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram76_run0 :=
  box19941_27_gram76_run0_eq

private def box19941_27_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram76_run0 0 0 3 11 (-129890654105475) false).map Grid.toRows)
private def box19941_27_gram76_left : Option (Grid 12) := box19941_27_gram76_leftRows.map Grid.ofRows
private theorem box19941_27_gram76_left_eq : splitChild? row19941Orientation.signs box19941_27_gram76_run0 0 0 3 11 (-129890654105475) false = box19941_27_gram76_left := by decide +kernel

private def box19941_27_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram76_run0 0 0 3 11 (-129890654105475) true).map Grid.toRows)
private def box19941_27_gram76_right : Option (Grid 12) := box19941_27_gram76_rightRows.map Grid.ofRows
private theorem box19941_27_gram76_right_eq : splitChild? row19941Orientation.signs box19941_27_gram76_run0 0 0 3 11 (-129890654105475) true = box19941_27_gram76_right := by decide +kernel

private def box19941_27_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram76_left.bind (run row19941Orientation.signs 20 0x21302153605250b140b1321071838173b073215370812130321087b381b3215353b143b1b731b031))).map Grid.toRows)
private def box19941_27_gram77_run0 : Option (Grid 12) := box19941_27_gram77_run0Rows.map Grid.ofRows
private theorem box19941_27_gram77_run0_eq : (box19941_27_gram76_left.bind (run row19941Orientation.signs 20 0x21302153605250b140b1321071838173b073215370812130321087b381b3215353b143b1b731b031)) = box19941_27_gram77_run0 := by decide +kernel

private theorem box19941_27_gram77_run : box19941_27_gram76_left.bind (run row19941Orientation.signs 20 0x21302153605250b140b1321071838173b073215370812130321087b381b3215353b143b1b731b031) = box19941_27_gram77_run0 :=
  box19941_27_gram77_run0_eq

private def box19941_27_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram77_run0 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram77_left : Option (Grid 12) := box19941_27_gram77_leftRows.map Grid.ofRows
private theorem box19941_27_gram77_left_eq : splitChild? row19941Orientation.signs box19941_27_gram77_run0 0 0 4 11 (39525703556789) false = box19941_27_gram77_left := by decide +kernel

private def box19941_27_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram77_run0 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram77_right : Option (Grid 12) := box19941_27_gram77_rightRows.map Grid.ofRows
private theorem box19941_27_gram77_right_eq : splitChild? row19941Orientation.signs box19941_27_gram77_run0 0 0 4 11 (39525703556789) true = box19941_27_gram77_right := by decide +kernel

private def box19941_27_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram77_left.bind (run row19941Orientation.signs 32 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251b3415341403184b064b021306120321043bab6a79076a0b460b4a8b387b3a0b370b3b7a380a37183b07321536052653250b19781b671a671b34153419041a031403164b0213063206120321043bab6a79184a8b3a1b381b3a0b3b7a387a3b0732153a043b671a671b341a3415341403143baa3b4a1b454b143b184b061203210))).map Grid.toRows)
private def box19941_27_gram78_run0 : Option (Grid 12) := box19941_27_gram78_run0Rows.map Grid.ofRows
private theorem box19941_27_gram78_run0_eq : (box19941_27_gram77_left.bind (run row19941Orientation.signs 32 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251b3415341403184b064b021306120321043bab6a79076a0b460b4a8b387b3a0b370b3b7a380a37183b07321536052653250b19781b671a671b34153419041a031403164b0213063206120321043bab6a79184a8b3a1b381b3a0b3b7a387a3b0732153a043b671a671b341a3415341403143baa3b4a1b454b143b184b061203210)) = box19941_27_gram78_run0 := by decide +kernel

private def box19941_27_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram78_run0.bind (run row19941Orientation.signs 32 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251b3415341403184b064b021306120321043bab6a79076a0b460b4a8b387b3a0b370b3b7a380a37183b07321536052653250b19781b671a671b34153419041a031))).map Grid.toRows)
private def box19941_27_gram78_run32 : Option (Grid 12) := box19941_27_gram78_run32Rows.map Grid.ofRows
private theorem box19941_27_gram78_run32_eq : (box19941_27_gram78_run0.bind (run row19941Orientation.signs 32 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251b3415341403184b064b021306120321043bab6a79076a0b460b4a8b387b3a0b370b3b7a380a37183b07321536052653250b19781b671a671b34153419041a031)) = box19941_27_gram78_run32 := by decide +kernel

private def box19941_27_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram78_run32.bind (run row19941Orientation.signs 29 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251))).map Grid.toRows)
private def box19941_27_gram78_run64 : Option (Grid 12) := box19941_27_gram78_run64Rows.map Grid.ofRows
private theorem box19941_27_gram78_run64_eq : (box19941_27_gram78_run32.bind (run row19941Orientation.signs 29 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251)) = box19941_27_gram78_run64 := by decide +kernel

private theorem box19941_27_gram78_run : box19941_27_gram77_left.bind (run row19941Orientation.signs 93 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251b3415341403184b064b021306120321043bab6a79076a0b460b4a8b387b3a0b370b3b7a380a37183b07321536052653250b19781b671a671b34153419041a031403164b0213063206120321043bab6a79184a8b3a1b381b3a0b3b7a387a3b0732153a043b671a671b341a3415341403143baa3b4a1b454b143b184b061203210) = box19941_27_gram78_run64 :=
  run_from_eq row19941Orientation.signs 32 61 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251b3415341403184b064b021306120321043bab6a79076a0b460b4a8b387b3a0b370b3b7a380a37183b07321536052653250b19781b671a671b34153419041a031403164b0213063206120321043bab6a79184a8b3a1b381b3a0b3b7a387a3b0732153a043b671a671b341a3415341403143baa3b4a1b454b143b184b061203210 box19941_27_gram78_run0_eq (run_from_eq row19941Orientation.signs 32 29 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251b3415341403184b064b021306120321043bab6a79076a0b460b4a8b387b3a0b370b3b7a380a37183b07321536052653250b19781b671a671b34153419041a031 box19941_27_gram78_run32_eq (box19941_27_gram78_run64_eq))

def box19941_27_gram78 : Tree 12 := .close 93 0x809480a39062605292b150b1403184b0b980b9402130321043bab265a0b460b491849084a8b381b3a0b380a38173b07321536532b6716351b251b3415341403184b064b021306120321043bab6a79076a0b460b4a8b387b3a0b370b3b7a380a37183b07321536052653250b19781b671a671b34153419041a031403164b0213063206120321043bab6a79184a8b3a1b381b3a0b3b7a387a3b0732153a043b671a671b341a3415341403143baa3b4a1b454b143b184b061203210
private theorem box19941_27_gram78_checked : box19941_27_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram78_run (by decide +kernel)

private def box19941_27_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram77_right.bind (run row19941Orientation.signs 25 0x21306120321043ba61b4a0b460b4a8b32153b671a34184b064b061203210a1b460b4a043b65240b1b671b251213061203210))).map Grid.toRows)
private def box19941_27_gram79_run0 : Option (Grid 12) := box19941_27_gram79_run0Rows.map Grid.ofRows
private theorem box19941_27_gram79_run0_eq : (box19941_27_gram77_right.bind (run row19941Orientation.signs 25 0x21306120321043ba61b4a0b460b4a8b32153b671a34184b064b061203210a1b460b4a043b65240b1b671b251213061203210)) = box19941_27_gram79_run0 := by decide +kernel

private theorem box19941_27_gram79_run : box19941_27_gram77_right.bind (run row19941Orientation.signs 25 0x21306120321043ba61b4a0b460b4a8b32153b671a34184b064b061203210a1b460b4a043b65240b1b671b251213061203210) = box19941_27_gram79_run0 :=
  box19941_27_gram79_run0_eq

private def box19941_27_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram79_run0 0 0 1 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram79_left : Option (Grid 12) := box19941_27_gram79_leftRows.map Grid.ofRows
private theorem box19941_27_gram79_left_eq : splitChild? row19941Orientation.signs box19941_27_gram79_run0 0 0 1 11 (67764750603253) false = box19941_27_gram79_left := by decide +kernel

private def box19941_27_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram79_run0 0 0 1 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram79_right : Option (Grid 12) := box19941_27_gram79_rightRows.map Grid.ofRows
private theorem box19941_27_gram79_right_eq : splitChild? row19941Orientation.signs box19941_27_gram79_run0 0 0 1 11 (67764750603253) true = box19941_27_gram79_right := by decide +kernel

private def box19941_27_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram79_left.bind (run row19941Orientation.signs 32 0x809480a3906292b1b980b94021303210b26560b49184a8b380a3215353629062653264b163b192b1b67184b0b9402130612032109076b26561b4a0b460b49184908480a3718381732153b6526052653250b140b19781b671b251a051a341904184b021306320612032109184a8b387b381b380a3b0732153a5b153b143b1a0b150b140b1b341b731b031))).map Grid.toRows)
private def box19941_27_gram80_run0 : Option (Grid 12) := box19941_27_gram80_run0Rows.map Grid.ofRows
private theorem box19941_27_gram80_run0_eq : (box19941_27_gram79_left.bind (run row19941Orientation.signs 32 0x809480a3906292b1b980b94021303210b26560b49184a8b380a3215353629062653264b163b192b1b67184b0b9402130612032109076b26561b4a0b460b49184908480a3718381732153b6526052653250b140b19781b671b251a051a341904184b021306320612032109184a8b387b381b380a3b0732153a5b153b143b1a0b150b140b1b341b731b031)) = box19941_27_gram80_run0 := by decide +kernel

private def box19941_27_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram80_run0.bind (run row19941Orientation.signs 32 0x809480a3906292b1b980b94021303210b26560b49184a8b380a3215353629062653264b163b192b1b67184b0b9402130612032109076b26561b4a0b460b49184908480a3718381732153))).map Grid.toRows)
private def box19941_27_gram80_run32 : Option (Grid 12) := box19941_27_gram80_run32Rows.map Grid.ofRows
private theorem box19941_27_gram80_run32_eq : (box19941_27_gram80_run0.bind (run row19941Orientation.signs 32 0x809480a3906292b1b980b94021303210b26560b49184a8b380a3215353629062653264b163b192b1b67184b0b9402130612032109076b26561b4a0b460b49184908480a3718381732153)) = box19941_27_gram80_run32 := by decide +kernel

private def box19941_27_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram80_run32.bind (run row19941Orientation.signs 5 0x809480a3906292b1b980))).map Grid.toRows)
private def box19941_27_gram80_run64 : Option (Grid 12) := box19941_27_gram80_run64Rows.map Grid.ofRows
private theorem box19941_27_gram80_run64_eq : (box19941_27_gram80_run32.bind (run row19941Orientation.signs 5 0x809480a3906292b1b980)) = box19941_27_gram80_run64 := by decide +kernel

private theorem box19941_27_gram80_run : box19941_27_gram79_left.bind (run row19941Orientation.signs 69 0x809480a3906292b1b980b94021303210b26560b49184a8b380a3215353629062653264b163b192b1b67184b0b9402130612032109076b26561b4a0b460b49184908480a3718381732153b6526052653250b140b19781b671b251a051a341904184b021306320612032109184a8b387b381b380a3b0732153a5b153b143b1a0b150b140b1b341b731b031) = box19941_27_gram80_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x809480a3906292b1b980b94021303210b26560b49184a8b380a3215353629062653264b163b192b1b67184b0b9402130612032109076b26561b4a0b460b49184908480a3718381732153b6526052653250b140b19781b671b251a051a341904184b021306320612032109184a8b387b381b380a3b0732153a5b153b143b1a0b150b140b1b341b731b031 box19941_27_gram80_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x809480a3906292b1b980b94021303210b26560b49184a8b380a3215353629062653264b163b192b1b67184b0b9402130612032109076b26561b4a0b460b49184908480a3718381732153 box19941_27_gram80_run32_eq (box19941_27_gram80_run64_eq))

def box19941_27_gram80 : Tree 12 := .close 69 0x809480a3906292b1b980b94021303210b26560b49184a8b380a3215353629062653264b163b192b1b67184b0b9402130612032109076b26561b4a0b460b49184908480a3718381732153b6526052653250b140b19781b671b251a051a341904184b021306320612032109184a8b387b381b380a3b0732153a5b153b143b1a0b150b140b1b341b731b031
private theorem box19941_27_gram80_checked : box19941_27_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram79_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram80_run (by decide +kernel)

private def box19941_27_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram79_right.bind (run row19941Orientation.signs 32 0x105353625361502121303210637561b421535362615265325341753164b063b0b63021306320321043bab6a7b073215360526532a6b154b1a3b163b153b150b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_27_gram81_run0 : Option (Grid 12) := box19941_27_gram81_run0Rows.map Grid.ofRows
private theorem box19941_27_gram81_run0_eq : (box19941_27_gram79_right.bind (run row19941Orientation.signs 32 0x105353625361502121303210637561b421535362615265325341753164b063b0b63021306320321043bab6a7b073215360526532a6b154b1a3b163b153b150b140b1b671b341b731b031)) = box19941_27_gram81_run0 := by decide +kernel

private def box19941_27_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram81_run0.bind (run row19941Orientation.signs 5 0x10535362536150212130))).map Grid.toRows)
private def box19941_27_gram81_run32 : Option (Grid 12) := box19941_27_gram81_run32Rows.map Grid.ofRows
private theorem box19941_27_gram81_run32_eq : (box19941_27_gram81_run0.bind (run row19941Orientation.signs 5 0x10535362536150212130)) = box19941_27_gram81_run32 := by decide +kernel

private theorem box19941_27_gram81_run : box19941_27_gram79_right.bind (run row19941Orientation.signs 37 0x105353625361502121303210637561b421535362615265325341753164b063b0b63021306320321043bab6a7b073215360526532a6b154b1a3b163b153b150b140b1b671b341b731b031) = box19941_27_gram81_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x105353625361502121303210637561b421535362615265325341753164b063b0b63021306320321043bab6a7b073215360526532a6b154b1a3b163b153b150b140b1b671b341b731b031 box19941_27_gram81_run0_eq (box19941_27_gram81_run32_eq)

def box19941_27_gram81 : Tree 12 := .close 37 0x105353625361502121303210637561b421535362615265325341753164b063b0b63021306320321043bab6a7b073215360526532a6b154b1a3b163b153b150b140b1b671b341b731b031
private theorem box19941_27_gram81_checked : box19941_27_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram79_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram81_run (by decide +kernel)

def box19941_27_gram79 : Tree 12 := .split 25 0x21306120321043ba61b4a0b460b4a8b32153b671a34184b064b061203210a1b460b4a043b65240b1b671b251213061203210 1 11 (67764750603253) box19941_27_gram80 box19941_27_gram81
private theorem box19941_27_gram79_checked : box19941_27_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram77_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram79_run box19941_27_gram79_left_eq box19941_27_gram79_right_eq box19941_27_gram80_checked box19941_27_gram81_checked

def box19941_27_gram77 : Tree 12 := .split 20 0x21302153605250b140b1321071838173b073215370812130321087b381b3215353b143b1b731b031 4 11 (39525703556789) box19941_27_gram78 box19941_27_gram79
private theorem box19941_27_gram77_checked : box19941_27_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram77_run box19941_27_gram77_left_eq box19941_27_gram77_right_eq box19941_27_gram78_checked box19941_27_gram79_checked

private def box19941_27_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram76_right.bind (run row19941Orientation.signs 12 0xb073653270b1657163206120605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_27_gram82_run0 : Option (Grid 12) := box19941_27_gram82_run0Rows.map Grid.ofRows
private theorem box19941_27_gram82_run0_eq : (box19941_27_gram76_right.bind (run row19941Orientation.signs 12 0xb073653270b1657163206120605250b1b073708187b381b3)) = box19941_27_gram82_run0 := by decide +kernel

private theorem box19941_27_gram82_run : box19941_27_gram76_right.bind (run row19941Orientation.signs 12 0xb073653270b1657163206120605250b1b073708187b381b3) = box19941_27_gram82_run0 :=
  box19941_27_gram82_run0_eq

private def box19941_27_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram82_run0 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram82_left : Option (Grid 12) := box19941_27_gram82_leftRows.map Grid.ofRows
private theorem box19941_27_gram82_left_eq : splitChild? row19941Orientation.signs box19941_27_gram82_run0 0 0 4 11 (39525703556789) false = box19941_27_gram82_left := by decide +kernel

private def box19941_27_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram82_run0 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram82_right : Option (Grid 12) := box19941_27_gram82_rightRows.map Grid.ofRows
private theorem box19941_27_gram82_right_eq : splitChild? row19941Orientation.signs box19941_27_gram82_run0 0 0 4 11 (39525703556789) true = box19941_27_gram82_right := by decide +kernel

private def box19941_27_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram82_left.bind (run row19941Orientation.signs 27 0x2130321061b460b4b07370b1b67164b021306120321060b4b0732153b6526052b671b25150314031b7a3a3415341435143baa1b454b1))).map Grid.toRows)
private def box19941_27_gram83_run0 : Option (Grid 12) := box19941_27_gram83_run0Rows.map Grid.ofRows
private theorem box19941_27_gram83_run0_eq : (box19941_27_gram82_left.bind (run row19941Orientation.signs 27 0x2130321061b460b4b07370b1b67164b021306120321060b4b0732153b6526052b671b25150314031b7a3a3415341435143baa1b454b1)) = box19941_27_gram83_run0 := by decide +kernel

private theorem box19941_27_gram83_run : box19941_27_gram82_left.bind (run row19941Orientation.signs 27 0x2130321061b460b4b07370b1b67164b021306120321060b4b0732153b6526052b671b25150314031b7a3a3415341435143baa1b454b1) = box19941_27_gram83_run0 :=
  box19941_27_gram83_run0_eq

private def box19941_27_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram83_run0 0 0 1 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram83_left : Option (Grid 12) := box19941_27_gram83_leftRows.map Grid.ofRows
private theorem box19941_27_gram83_left_eq : splitChild? row19941Orientation.signs box19941_27_gram83_run0 0 0 1 11 (67764750603253) false = box19941_27_gram83_left := by decide +kernel

private def box19941_27_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram83_run0 0 0 1 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram83_right : Option (Grid 12) := box19941_27_gram83_rightRows.map Grid.ofRows
private theorem box19941_27_gram83_right_eq : splitChild? row19941Orientation.signs box19941_27_gram83_run0 0 0 1 11 (67764750603253) true = box19941_27_gram83_right := by decide +kernel

private def box19941_27_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram83_left.bind (run row19941Orientation.signs 28 0x6540652060b4b654b0545062b6526052b25164b021306520321060b42153b6526052653264b154b150b140b1b671b251b051b03163206120))).map Grid.toRows)
private def box19941_27_gram84_run0 : Option (Grid 12) := box19941_27_gram84_run0Rows.map Grid.ofRows
private theorem box19941_27_gram84_run0_eq : (box19941_27_gram83_left.bind (run row19941Orientation.signs 28 0x6540652060b4b654b0545062b6526052b25164b021306520321060b42153b6526052653264b154b150b140b1b671b251b051b03163206120)) = box19941_27_gram84_run0 := by decide +kernel

private theorem box19941_27_gram84_run : box19941_27_gram83_left.bind (run row19941Orientation.signs 28 0x6540652060b4b654b0545062b6526052b25164b021306520321060b42153b6526052653264b154b150b140b1b671b251b051b03163206120) = box19941_27_gram84_run0 :=
  box19941_27_gram84_run0_eq

def box19941_27_gram84 : Tree 12 := .close 28 0x6540652060b4b654b0545062b6526052b25164b021306520321060b42153b6526052653264b154b150b140b1b671b251b051b03163206120
private theorem box19941_27_gram84_checked : box19941_27_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram83_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram84_run (by decide +kernel)

private def box19941_27_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram83_right.bind (run row19941Orientation.signs 32 0x809480a3906260526532a0519231503184b06320321060b49384918481a3b0a384b064b080a3215360526532b671b051a051a34153419041503140312130321043bab6a79184a8b3a1b3a0b3b7a32153a043a6714351a3415341403184b063206120a5b4a1b460b481b354b143b1b671b051b731))).map Grid.toRows)
private def box19941_27_gram85_run0 : Option (Grid 12) := box19941_27_gram85_run0Rows.map Grid.ofRows
private theorem box19941_27_gram85_run0_eq : (box19941_27_gram83_right.bind (run row19941Orientation.signs 32 0x809480a3906260526532a0519231503184b06320321060b49384918481a3b0a384b064b080a3215360526532b671b051a051a34153419041503140312130321043bab6a79184a8b3a1b3a0b3b7a32153a043a6714351a3415341403184b063206120a5b4a1b460b481b354b143b1b671b051b731)) = box19941_27_gram85_run0 := by decide +kernel

private def box19941_27_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram85_run0.bind (run row19941Orientation.signs 26 0x809480a3906260526532a0519231503184b06320321060b49384918481a3b0a384b064b080a3215360526532b671b051a051a341))).map Grid.toRows)
private def box19941_27_gram85_run32 : Option (Grid 12) := box19941_27_gram85_run32Rows.map Grid.ofRows
private theorem box19941_27_gram85_run32_eq : (box19941_27_gram85_run0.bind (run row19941Orientation.signs 26 0x809480a3906260526532a0519231503184b06320321060b49384918481a3b0a384b064b080a3215360526532b671b051a051a341)) = box19941_27_gram85_run32 := by decide +kernel

private theorem box19941_27_gram85_run : box19941_27_gram83_right.bind (run row19941Orientation.signs 58 0x809480a3906260526532a0519231503184b06320321060b49384918481a3b0a384b064b080a3215360526532b671b051a051a34153419041503140312130321043bab6a79184a8b3a1b3a0b3b7a32153a043a6714351a3415341403184b063206120a5b4a1b460b481b354b143b1b671b051b731) = box19941_27_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x809480a3906260526532a0519231503184b06320321060b49384918481a3b0a384b064b080a3215360526532b671b051a051a34153419041503140312130321043bab6a79184a8b3a1b3a0b3b7a32153a043a6714351a3415341403184b063206120a5b4a1b460b481b354b143b1b671b051b731 box19941_27_gram85_run0_eq (box19941_27_gram85_run32_eq)

def box19941_27_gram85 : Tree 12 := .close 58 0x809480a3906260526532a0519231503184b06320321060b49384918481a3b0a384b064b080a3215360526532b671b051a051a34153419041503140312130321043bab6a79184a8b3a1b3a0b3b7a32153a043a6714351a3415341403184b063206120a5b4a1b460b481b354b143b1b671b051b731
private theorem box19941_27_gram85_checked : box19941_27_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram83_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram85_run (by decide +kernel)

def box19941_27_gram83 : Tree 12 := .split 27 0x2130321061b460b4b07370b1b67164b021306120321060b4b0732153b6526052b671b25150314031b7a3a3415341435143baa1b454b1 1 11 (67764750603253) box19941_27_gram84 box19941_27_gram85
private theorem box19941_27_gram83_checked : box19941_27_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram83_run box19941_27_gram83_left_eq box19941_27_gram83_right_eq box19941_27_gram84_checked box19941_27_gram85_checked

private theorem box19941_27_gram86_run : box19941_27_gram82_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram82_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram82_right

private def box19941_27_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram82_right 0 0 1 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram86_left : Option (Grid 12) := box19941_27_gram86_leftRows.map Grid.ofRows
private theorem box19941_27_gram86_left_eq : splitChild? row19941Orientation.signs box19941_27_gram82_right 0 0 1 11 (67764750603253) false = box19941_27_gram86_left := by decide +kernel

private def box19941_27_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram82_right 0 0 1 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram86_right : Option (Grid 12) := box19941_27_gram86_rightRows.map Grid.ofRows
private theorem box19941_27_gram86_right_eq : splitChild? row19941Orientation.signs box19941_27_gram82_right 0 0 1 11 (67764750603253) true = box19941_27_gram86_right := by decide +kernel

private def box19941_27_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram86_left.bind (run row19941Orientation.signs 32 0x814084308130809490626052653263519041923161b0b6802130321060b4869493849184215343b1b671435184b064b081b061b05310431080b3b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_27_gram87_run0 : Option (Grid 12) := box19941_27_gram87_run0Rows.map Grid.ofRows
private theorem box19941_27_gram87_run0_eq : (box19941_27_gram86_left.bind (run row19941Orientation.signs 32 0x814084308130809490626052653263519041923161b0b6802130321060b4869493849184215343b1b671435184b064b081b061b05310431080b3b652605254b150b140b1b671b251b051b731b031)) = box19941_27_gram87_run0 := by decide +kernel

private def box19941_27_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram87_run0.bind (run row19941Orientation.signs 7 0x8140843081308094906260526532))).map Grid.toRows)
private def box19941_27_gram87_run32 : Option (Grid 12) := box19941_27_gram87_run32Rows.map Grid.ofRows
private theorem box19941_27_gram87_run32_eq : (box19941_27_gram87_run0.bind (run row19941Orientation.signs 7 0x8140843081308094906260526532)) = box19941_27_gram87_run32 := by decide +kernel

private theorem box19941_27_gram87_run : box19941_27_gram86_left.bind (run row19941Orientation.signs 39 0x814084308130809490626052653263519041923161b0b6802130321060b4869493849184215343b1b671435184b064b081b061b05310431080b3b652605254b150b140b1b671b251b051b731b031) = box19941_27_gram87_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x814084308130809490626052653263519041923161b0b6802130321060b4869493849184215343b1b671435184b064b081b061b05310431080b3b652605254b150b140b1b671b251b051b731b031 box19941_27_gram87_run0_eq (box19941_27_gram87_run32_eq)

def box19941_27_gram87 : Tree 12 := .close 39 0x814084308130809490626052653263519041923161b0b6802130321060b4869493849184215343b1b671435184b064b081b061b05310431080b3b652605254b150b140b1b671b251b051b731b031
private theorem box19941_27_gram87_checked : box19941_27_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram86_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram87_run (by decide +kernel)

private def box19941_27_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram86_right.bind (run row19941Orientation.signs 19 0x43ba61b460b4605264b150b140b1b6714351a051a5b4a1b4b073b65254b170b1b251b051b731))).map Grid.toRows)
private def box19941_27_gram88_run0 : Option (Grid 12) := box19941_27_gram88_run0Rows.map Grid.ofRows
private theorem box19941_27_gram88_run0_eq : (box19941_27_gram86_right.bind (run row19941Orientation.signs 19 0x43ba61b460b4605264b150b140b1b6714351a051a5b4a1b4b073b65254b170b1b251b051b731)) = box19941_27_gram88_run0 := by decide +kernel

private theorem box19941_27_gram88_run : box19941_27_gram86_right.bind (run row19941Orientation.signs 19 0x43ba61b460b4605264b150b140b1b6714351a051a5b4a1b4b073b65254b170b1b251b051b731) = box19941_27_gram88_run0 :=
  box19941_27_gram88_run0_eq

private def box19941_27_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram88_run0 0 0 3 11 (-124242844696182) false).map Grid.toRows)
private def box19941_27_gram88_left : Option (Grid 12) := box19941_27_gram88_leftRows.map Grid.ofRows
private theorem box19941_27_gram88_left_eq : splitChild? row19941Orientation.signs box19941_27_gram88_run0 0 0 3 11 (-124242844696182) false = box19941_27_gram88_left := by decide +kernel

private def box19941_27_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram88_run0 0 0 3 11 (-124242844696182) true).map Grid.toRows)
private def box19941_27_gram88_right : Option (Grid 12) := box19941_27_gram88_rightRows.map Grid.ofRows
private theorem box19941_27_gram88_right_eq : splitChild? row19941Orientation.signs box19941_27_gram88_run0 0 0 3 11 (-124242844696182) true = box19941_27_gram88_right := by decide +kernel

private def box19941_27_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram88_left.bind (run row19941Orientation.signs 32 0x8094906292b1b981b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b671a051904184b064b0213061203210b6a7a0b460b4918480a3718381732153605250b140b1b671534184b064b0a6306320612043baa0b460b4a8b387b381b370b3b073a3b153b1b731b031))).map Grid.toRows)
private def box19941_27_gram89_run0 : Option (Grid 12) := box19941_27_gram89_run0Rows.map Grid.ofRows
private theorem box19941_27_gram89_run0_eq : (box19941_27_gram88_left.bind (run row19941Orientation.signs 32 0x8094906292b1b981b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b671a051904184b064b0213061203210b6a7a0b460b4918480a3718381732153605250b140b1b671534184b064b0a6306320612043baa0b460b4a8b387b381b370b3b073a3b153b1b731b031)) = box19941_27_gram89_run0 := by decide +kernel

private def box19941_27_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram89_run0.bind (run row19941Orientation.signs 26 0x8094906292b1b981b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b671a051904184b064b02130))).map Grid.toRows)
private def box19941_27_gram89_run32 : Option (Grid 12) := box19941_27_gram89_run32Rows.map Grid.ofRows
private theorem box19941_27_gram89_run32_eq : (box19941_27_gram89_run0.bind (run row19941Orientation.signs 26 0x8094906292b1b981b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b671a051904184b064b02130)) = box19941_27_gram89_run32 := by decide +kernel

private theorem box19941_27_gram89_run : box19941_27_gram88_left.bind (run row19941Orientation.signs 58 0x8094906292b1b981b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b671a051904184b064b0213061203210b6a7a0b460b4918480a3718381732153605250b140b1b671534184b064b0a6306320612043baa0b460b4a8b387b381b370b3b073a3b153b1b731b031) = box19941_27_gram89_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x8094906292b1b981b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b671a051904184b064b0213061203210b6a7a0b460b4918480a3718381732153605250b140b1b671534184b064b0a6306320612043baa0b460b4a8b387b381b370b3b073a3b153b1b731b031 box19941_27_gram89_run0_eq (box19941_27_gram89_run32_eq)

def box19941_27_gram89 : Tree 12 := .close 58 0x8094906292b1b981b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b671a051904184b064b0213061203210b6a7a0b460b4918480a3718381732153605250b140b1b671534184b064b0a6306320612043baa0b460b4a8b387b381b370b3b073a3b153b1b731b031
private theorem box19941_27_gram89_checked : box19941_27_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram88_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram89_run (by decide +kernel)

private def box19941_27_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram88_right.bind (run row19941Orientation.signs 32 0x6530631061b460b4b6545062605253b16351534164b061b0b6a0b680a6306520a0b460b4869484b380b36052653264b1a3b143b150b140b1b671b03163206120))).map Grid.toRows)
private def box19941_27_gram90_run0 : Option (Grid 12) := box19941_27_gram90_run0Rows.map Grid.ofRows
private theorem box19941_27_gram90_run0_eq : (box19941_27_gram88_right.bind (run row19941Orientation.signs 32 0x6530631061b460b4b6545062605253b16351534164b061b0b6a0b680a6306520a0b460b4869484b380b36052653264b1a3b143b150b140b1b671b03163206120)) = box19941_27_gram90_run0 := by decide +kernel

private theorem box19941_27_gram90_run : box19941_27_gram88_right.bind (run row19941Orientation.signs 32 0x6530631061b460b4b6545062605253b16351534164b061b0b6a0b680a6306520a0b460b4869484b380b36052653264b1a3b143b150b140b1b671b03163206120) = box19941_27_gram90_run0 :=
  box19941_27_gram90_run0_eq

def box19941_27_gram90 : Tree 12 := .close 32 0x6530631061b460b4b6545062605253b16351534164b061b0b6a0b680a6306520a0b460b4869484b380b36052653264b1a3b143b150b140b1b671b03163206120
private theorem box19941_27_gram90_checked : box19941_27_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram90_run (by decide +kernel)

def box19941_27_gram88 : Tree 12 := .split 19 0x43ba61b460b4605264b150b140b1b6714351a051a5b4a1b4b073b65254b170b1b251b051b731 3 11 (-124242844696182) box19941_27_gram89 box19941_27_gram90
private theorem box19941_27_gram88_checked : box19941_27_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram86_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram88_run box19941_27_gram88_left_eq box19941_27_gram88_right_eq box19941_27_gram89_checked box19941_27_gram90_checked

def box19941_27_gram86 : Tree 12 := .split 0 0x0 1 11 (67764750603253) box19941_27_gram87 box19941_27_gram88
private theorem box19941_27_gram86_checked : box19941_27_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram86_run box19941_27_gram86_left_eq box19941_27_gram86_right_eq box19941_27_gram87_checked box19941_27_gram88_checked

def box19941_27_gram82 : Tree 12 := .split 12 0xb073653270b1657163206120605250b1b073708187b381b3 4 11 (39525703556789) box19941_27_gram83 box19941_27_gram86
private theorem box19941_27_gram82_checked : box19941_27_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram76_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram82_run box19941_27_gram82_left_eq box19941_27_gram82_right_eq box19941_27_gram83_checked box19941_27_gram86_checked

def box19941_27_gram76 : Tree 12 := .split 1 0xb051 3 11 (-129890654105475) box19941_27_gram77 box19941_27_gram82
theorem box19941_27_gram76_checked : box19941_27_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram58_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram76_run box19941_27_gram76_left_eq box19941_27_gram76_right_eq box19941_27_gram77_checked box19941_27_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
