module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

/-! # Gram checks for row 27029 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram15_left.bind (run row27029Orientation.signs 6 0xb251b0515021321021b5b781))).map Grid.toRows)
private def box27029_14_gram16_run0 : Option (Grid 12) := box27029_14_gram16_run0Rows.map Grid.ofRows
private theorem box27029_14_gram16_run0_eq : (box27029_14_gram15_left.bind (run row27029Orientation.signs 6 0xb251b0515021321021b5b781)) = box27029_14_gram16_run0 := by decide +kernel

private theorem box27029_14_gram16_run : box27029_14_gram15_left.bind (run row27029Orientation.signs 6 0xb251b0515021321021b5b781) = box27029_14_gram16_run0 :=
  box27029_14_gram16_run0_eq

private def box27029_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram16_run0 0 0 3 11 (-62301049663311) false).map Grid.toRows)
private def box27029_14_gram16_left : Option (Grid 12) := box27029_14_gram16_leftRows.map Grid.ofRows
private theorem box27029_14_gram16_left_eq : splitChild? row27029Orientation.signs box27029_14_gram16_run0 0 0 3 11 (-62301049663311) false = box27029_14_gram16_left := by decide +kernel

private def box27029_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram16_run0 0 0 3 11 (-62301049663311) true).map Grid.toRows)
private def box27029_14_gram16_right : Option (Grid 12) := box27029_14_gram16_rightRows.map Grid.ofRows
private theorem box27029_14_gram16_right_eq : splitChild? row27029Orientation.signs box27029_14_gram16_run0 0 0 3 11 (-62301049663311) true = box27029_14_gram16_right := by decide +kernel

private theorem box27029_14_gram17_run : box27029_14_gram16_left.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram16_left :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram16_left

private def box27029_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram16_left 0 0 1 11 (67144344626667) false).map Grid.toRows)
private def box27029_14_gram17_left : Option (Grid 12) := box27029_14_gram17_leftRows.map Grid.ofRows
private theorem box27029_14_gram17_left_eq : splitChild? row27029Orientation.signs box27029_14_gram16_left 0 0 1 11 (67144344626667) false = box27029_14_gram17_left := by decide +kernel

private def box27029_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram16_left 0 0 1 11 (67144344626667) true).map Grid.toRows)
private def box27029_14_gram17_right : Option (Grid 12) := box27029_14_gram17_rightRows.map Grid.ofRows
private theorem box27029_14_gram17_right_eq : splitChild? row27029Orientation.signs box27029_14_gram16_left 0 0 1 11 (67144344626667) true = box27029_14_gram17_right := by decide +kernel

private def box27029_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram17_left.bind (run row27029Orientation.signs 5 0xb73173b871b5b781b751))).map Grid.toRows)
private def box27029_14_gram18_run0 : Option (Grid 12) := box27029_14_gram18_run0Rows.map Grid.ofRows
private theorem box27029_14_gram18_run0_eq : (box27029_14_gram17_left.bind (run row27029Orientation.signs 5 0xb73173b871b5b781b751)) = box27029_14_gram18_run0 := by decide +kernel

private theorem box27029_14_gram18_run : box27029_14_gram17_left.bind (run row27029Orientation.signs 5 0xb73173b871b5b781b751) = box27029_14_gram18_run0 :=
  box27029_14_gram18_run0_eq

def box27029_14_gram18 : Tree 12 := .close 5 0xb73173b871b5b781b751
private theorem box27029_14_gram18_checked : box27029_14_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram18_run (by decide +kernel)

private def box27029_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram17_right.bind (run row27029Orientation.signs 4 0xb751b451543153b1))).map Grid.toRows)
private def box27029_14_gram19_run0 : Option (Grid 12) := box27029_14_gram19_run0Rows.map Grid.ofRows
private theorem box27029_14_gram19_run0_eq : (box27029_14_gram17_right.bind (run row27029Orientation.signs 4 0xb751b451543153b1)) = box27029_14_gram19_run0 := by decide +kernel

private theorem box27029_14_gram19_run : box27029_14_gram17_right.bind (run row27029Orientation.signs 4 0xb751b451543153b1) = box27029_14_gram19_run0 :=
  box27029_14_gram19_run0_eq

private def box27029_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram19_run0 0 0 3 11 (-79062393365612) false).map Grid.toRows)
private def box27029_14_gram19_left : Option (Grid 12) := box27029_14_gram19_leftRows.map Grid.ofRows
private theorem box27029_14_gram19_left_eq : splitChild? row27029Orientation.signs box27029_14_gram19_run0 0 0 3 11 (-79062393365612) false = box27029_14_gram19_left := by decide +kernel

private def box27029_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram19_run0 0 0 3 11 (-79062393365612) true).map Grid.toRows)
private def box27029_14_gram19_right : Option (Grid 12) := box27029_14_gram19_rightRows.map Grid.ofRows
private theorem box27029_14_gram19_right_eq : splitChild? row27029Orientation.signs box27029_14_gram19_run0 0 0 3 11 (-79062393365612) true = box27029_14_gram19_right := by decide +kernel

private def box27029_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram19_left.bind (run row27029Orientation.signs 23 0x54a774a5a47554a15471743173b8a175b75171b574b37483b781a451b410541073b8a1b884b381b350b1b431b031))).map Grid.toRows)
private def box27029_14_gram20_run0 : Option (Grid 12) := box27029_14_gram20_run0Rows.map Grid.ofRows
private theorem box27029_14_gram20_run0_eq : (box27029_14_gram19_left.bind (run row27029Orientation.signs 23 0x54a774a5a47554a15471743173b8a175b75171b574b37483b781a451b410541073b8a1b884b381b350b1b431b031)) = box27029_14_gram20_run0 := by decide +kernel

private theorem box27029_14_gram20_run : box27029_14_gram19_left.bind (run row27029Orientation.signs 23 0x54a774a5a47554a15471743173b8a175b75171b574b37483b781a451b410541073b8a1b884b381b350b1b431b031) = box27029_14_gram20_run0 :=
  box27029_14_gram20_run0_eq

def box27029_14_gram20 : Tree 12 := .close 23 0x54a774a5a47554a15471743173b8a175b75171b574b37483b781a451b410541073b8a1b884b381b350b1b431b031
private theorem box27029_14_gram20_checked : box27029_14_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram20_run (by decide +kernel)

private def box27029_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram19_right.bind (run row27029Orientation.signs 32 0xb392b9629352b94295424231324021404230321042a992b6b2963295b9a395a3b953a2539253a451a3414231213032103295ba75a175935495a39253a3b1b7514230541095baa3b8a1b571b5ba7593b4b781a451b431502121b0b4105410b210a1b881b353b150b1b031))).map Grid.toRows)
private def box27029_14_gram21_run0 : Option (Grid 12) := box27029_14_gram21_run0Rows.map Grid.ofRows
private theorem box27029_14_gram21_run0_eq : (box27029_14_gram19_right.bind (run row27029Orientation.signs 32 0xb392b9629352b94295424231324021404230321042a992b6b2963295b9a395a3b953a2539253a451a3414231213032103295ba75a175935495a39253a3b1b7514230541095baa3b8a1b571b5ba7593b4b781a451b431502121b0b4105410b210a1b881b353b150b1b031)) = box27029_14_gram21_run0 := by decide +kernel

private def box27029_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram21_run0.bind (run row27029Orientation.signs 21 0xb392b9629352b94295424231324021404230321042a992b6b2963295b9a395a3b953a2539253a451a341))).map Grid.toRows)
private def box27029_14_gram21_run32 : Option (Grid 12) := box27029_14_gram21_run32Rows.map Grid.ofRows
private theorem box27029_14_gram21_run32_eq : (box27029_14_gram21_run0.bind (run row27029Orientation.signs 21 0xb392b9629352b94295424231324021404230321042a992b6b2963295b9a395a3b953a2539253a451a341)) = box27029_14_gram21_run32 := by decide +kernel

private theorem box27029_14_gram21_run : box27029_14_gram19_right.bind (run row27029Orientation.signs 53 0xb392b9629352b94295424231324021404230321042a992b6b2963295b9a395a3b953a2539253a451a3414231213032103295ba75a175935495a39253a3b1b7514230541095baa3b8a1b571b5ba7593b4b781a451b431502121b0b4105410b210a1b881b353b150b1b031) = box27029_14_gram21_run32 :=
  run_from_eq row27029Orientation.signs 32 21 0xb392b9629352b94295424231324021404230321042a992b6b2963295b9a395a3b953a2539253a451a3414231213032103295ba75a175935495a39253a3b1b7514230541095baa3b8a1b571b5ba7593b4b781a451b431502121b0b4105410b210a1b881b353b150b1b031 box27029_14_gram21_run0_eq (box27029_14_gram21_run32_eq)

def box27029_14_gram21 : Tree 12 := .close 53 0xb392b9629352b94295424231324021404230321042a992b6b2963295b9a395a3b953a2539253a451a3414231213032103295ba75a175935495a39253a3b1b7514230541095baa3b8a1b571b5ba7593b4b781a451b431502121b0b4105410b210a1b881b353b150b1b031
private theorem box27029_14_gram21_checked : box27029_14_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram21_run (by decide +kernel)

def box27029_14_gram19 : Tree 12 := .split 4 0xb751b451543153b1 3 11 (-79062393365612) box27029_14_gram20 box27029_14_gram21
private theorem box27029_14_gram19_checked : box27029_14_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram19_run box27029_14_gram19_left_eq box27029_14_gram19_right_eq box27029_14_gram20_checked box27029_14_gram21_checked

def box27029_14_gram17 : Tree 12 := .split 0 0x0 1 11 (67144344626667) box27029_14_gram18 box27029_14_gram19
private theorem box27029_14_gram17_checked : box27029_14_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram17_run box27029_14_gram17_left_eq box27029_14_gram17_right_eq box27029_14_gram18_checked box27029_14_gram19_checked

private def box27029_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram16_right.bind (run row27029Orientation.signs 32 0x63a9a3b8a39693b4a694a6b364b3b963b45363b2a37273526352a3b152b132b1b251a251b431b231b32121306320541053103210a1b5ba75a47593b4b453b15232b150b1b751b251b431b231b03174215021423021305410b31053103210b152605232b150b17451b251b0514231b0315021b430423021305410b2103210a3b871b521b3b15232b150b1b231b031))).map Grid.toRows)
private def box27029_14_gram22_run0 : Option (Grid 12) := box27029_14_gram22_run0Rows.map Grid.ofRows
private theorem box27029_14_gram22_run0_eq : (box27029_14_gram16_right.bind (run row27029Orientation.signs 32 0x63a9a3b8a39693b4a694a6b364b3b963b45363b2a37273526352a3b152b132b1b251a251b431b231b32121306320541053103210a1b5ba75a47593b4b453b15232b150b1b751b251b431b231b03174215021423021305410b31053103210b152605232b150b17451b251b0514231b0315021b430423021305410b2103210a3b871b521b3b15232b150b1b231b031)) = box27029_14_gram22_run0 := by decide +kernel

private def box27029_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram22_run0.bind (run row27029Orientation.signs 32 0x63a9a3b8a39693b4a694a6b364b3b963b45363b2a37273526352a3b152b132b1b251a251b431b231b32121306320541053103210a1b5ba75a47593b4b453b15232b150b1b751b251b431b231b031))).map Grid.toRows)
private def box27029_14_gram22_run32 : Option (Grid 12) := box27029_14_gram22_run32Rows.map Grid.ofRows
private theorem box27029_14_gram22_run32_eq : (box27029_14_gram22_run0.bind (run row27029Orientation.signs 32 0x63a9a3b8a39693b4a694a6b364b3b963b45363b2a37273526352a3b152b132b1b251a251b431b231b32121306320541053103210a1b5ba75a47593b4b453b15232b150b1b751b251b431b231b031)) = box27029_14_gram22_run32 := by decide +kernel

private def box27029_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram22_run32.bind (run row27029Orientation.signs 7 0x63a9a3b8a39693b4a694a6b364b3))).map Grid.toRows)
private def box27029_14_gram22_run64 : Option (Grid 12) := box27029_14_gram22_run64Rows.map Grid.ofRows
private theorem box27029_14_gram22_run64_eq : (box27029_14_gram22_run32.bind (run row27029Orientation.signs 7 0x63a9a3b8a39693b4a694a6b364b3)) = box27029_14_gram22_run64 := by decide +kernel

private theorem box27029_14_gram22_run : box27029_14_gram16_right.bind (run row27029Orientation.signs 71 0x63a9a3b8a39693b4a694a6b364b3b963b45363b2a37273526352a3b152b132b1b251a251b431b231b32121306320541053103210a1b5ba75a47593b4b453b15232b150b1b751b251b431b231b03174215021423021305410b31053103210b152605232b150b17451b251b0514231b0315021b430423021305410b2103210a3b871b521b3b15232b150b1b231b031) = box27029_14_gram22_run64 :=
  run_from_eq row27029Orientation.signs 32 39 0x63a9a3b8a39693b4a694a6b364b3b963b45363b2a37273526352a3b152b132b1b251a251b431b231b32121306320541053103210a1b5ba75a47593b4b453b15232b150b1b751b251b431b231b03174215021423021305410b31053103210b152605232b150b17451b251b0514231b0315021b430423021305410b2103210a3b871b521b3b15232b150b1b231b031 box27029_14_gram22_run0_eq (run_from_eq row27029Orientation.signs 32 7 0x63a9a3b8a39693b4a694a6b364b3b963b45363b2a37273526352a3b152b132b1b251a251b431b231b32121306320541053103210a1b5ba75a47593b4b453b15232b150b1b751b251b431b231b031 box27029_14_gram22_run32_eq (box27029_14_gram22_run64_eq))

def box27029_14_gram22 : Tree 12 := .close 71 0x63a9a3b8a39693b4a694a6b364b3b963b45363b2a37273526352a3b152b132b1b251a251b431b231b32121306320541053103210a1b5ba75a47593b4b453b15232b150b1b751b251b431b231b03174215021423021305410b31053103210b152605232b150b17451b251b0514231b0315021b430423021305410b2103210a3b871b521b3b15232b150b1b231b031
private theorem box27029_14_gram22_checked : box27029_14_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram22_run (by decide +kernel)

def box27029_14_gram16 : Tree 12 := .split 6 0xb251b0515021321021b5b781 3 11 (-62301049663311) box27029_14_gram17 box27029_14_gram22
theorem box27029_14_gram16_checked : box27029_14_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram16_run box27029_14_gram16_left_eq box27029_14_gram16_right_eq box27029_14_gram17_checked box27029_14_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
