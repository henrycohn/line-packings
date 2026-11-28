module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram677_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram678_run0 : Option (Grid 12) := box27686_11_gram678_run0Rows.map Grid.ofRows
private theorem box27686_11_gram678_run0_eq : (box27686_11_gram677_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram678_run0 := by decide +kernel

private theorem box27686_11_gram678_run : box27686_11_gram677_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram678_run0 :=
  box27686_11_gram678_run0_eq

private def box27686_11_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram678_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram678_left : Option (Grid 12) := box27686_11_gram678_leftRows.map Grid.ofRows
private theorem box27686_11_gram678_left_eq : splitChild? row27686Orientation.signs box27686_11_gram678_run0 0 0 1 10 (89453929917238) false = box27686_11_gram678_left := by decide +kernel

private def box27686_11_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram678_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram678_right : Option (Grid 12) := box27686_11_gram678_rightRows.map Grid.ofRows
private theorem box27686_11_gram678_right_eq : splitChild? row27686Orientation.signs box27686_11_gram678_run0 0 0 1 10 (89453929917238) true = box27686_11_gram678_right := by decide +kernel

private def box27686_11_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram678_left.bind (run row27686Orientation.signs 32 0x87418490981071849174817497838173807387a184a180914081874190318490981084a79174819397839173807387a14081987197319031849098109174819397839173987197319180981091749783983084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram679_run0 : Option (Grid 12) := box27686_11_gram679_run0Rows.map Grid.ofRows
private theorem box27686_11_gram679_run0_eq : (box27686_11_gram678_left.bind (run row27686Orientation.signs 32 0x87418490981071849174817497838173807387a184a180914081874190318490981084a79174819397839173807387a14081987197319031849098109174819397839173987197319180981091749783983084a7807387a1a471)) = box27686_11_gram679_run0 := by decide +kernel

private def box27686_11_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram679_run0.bind (run row27686Orientation.signs 13 0x87418490981071849174817497838173807387a184a180914081))).map Grid.toRows)
private def box27686_11_gram679_run32 : Option (Grid 12) := box27686_11_gram679_run32Rows.map Grid.ofRows
private theorem box27686_11_gram679_run32_eq : (box27686_11_gram679_run0.bind (run row27686Orientation.signs 13 0x87418490981071849174817497838173807387a184a180914081)) = box27686_11_gram679_run32 := by decide +kernel

private theorem box27686_11_gram679_run : box27686_11_gram678_left.bind (run row27686Orientation.signs 45 0x87418490981071849174817497838173807387a184a180914081874190318490981084a79174819397839173807387a14081987197319031849098109174819397839173987197319180981091749783983084a7807387a1a471) = box27686_11_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x87418490981071849174817497838173807387a184a180914081874190318490981084a79174819397839173807387a14081987197319031849098109174819397839173987197319180981091749783983084a7807387a1a471 box27686_11_gram679_run0_eq (box27686_11_gram679_run32_eq)

def box27686_11_gram679 : Tree 12 := .close 45 0x87418490981071849174817497838173807387a184a180914081874190318490981084a79174819397839173807387a14081987197319031849098109174819397839173987197319180981091749783983084a7807387a1a471
private theorem box27686_11_gram679_checked : box27686_11_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram679_run (by decide +kernel)

private def box27686_11_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram678_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_11_gram680_run0 : Option (Grid 12) := box27686_11_gram680_run0Rows.map Grid.ofRows
private theorem box27686_11_gram680_run0_eq : (box27686_11_gram678_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_11_gram680_run0 := by decide +kernel

private theorem box27686_11_gram680_run : box27686_11_gram678_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_11_gram680_run0 :=
  box27686_11_gram680_run0_eq

private def box27686_11_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram680_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram680_left : Option (Grid 12) := box27686_11_gram680_leftRows.map Grid.ofRows
private theorem box27686_11_gram680_left_eq : splitChild? row27686Orientation.signs box27686_11_gram680_run0 0 0 3 7 (73918615040905) false = box27686_11_gram680_left := by decide +kernel

private def box27686_11_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram680_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram680_right : Option (Grid 12) := box27686_11_gram680_rightRows.map Grid.ofRows
private theorem box27686_11_gram680_right_eq : splitChild? row27686Orientation.signs box27686_11_gram680_run0 0 0 3 7 (73918615040905) true = box27686_11_gram680_right := by decide +kernel

private def box27686_11_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram680_left.bind (run row27686Orientation.signs 32 0x81939173981091749783807387a181939173981091749783807387a18193917398109174978387a1819391739810917497839810917497839840849098408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_11_gram681_run0 : Option (Grid 12) := box27686_11_gram681_run0Rows.map Grid.ofRows
private theorem box27686_11_gram681_run0_eq : (box27686_11_gram680_left.bind (run row27686Orientation.signs 32 0x81939173981091749783807387a181939173981091749783807387a18193917398109174978387a1819391739810917497839810917497839840849098408473807387a1403187a38493a37143717031)) = box27686_11_gram681_run0 := by decide +kernel

private def box27686_11_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram681_run0.bind (run row27686Orientation.signs 8 0x81939173981091749783807387a18193))).map Grid.toRows)
private def box27686_11_gram681_run32 : Option (Grid 12) := box27686_11_gram681_run32Rows.map Grid.ofRows
private theorem box27686_11_gram681_run32_eq : (box27686_11_gram681_run0.bind (run row27686Orientation.signs 8 0x81939173981091749783807387a18193)) = box27686_11_gram681_run32 := by decide +kernel

private theorem box27686_11_gram681_run : box27686_11_gram680_left.bind (run row27686Orientation.signs 40 0x81939173981091749783807387a181939173981091749783807387a18193917398109174978387a1819391739810917497839810917497839840849098408473807387a1403187a38493a37143717031) = box27686_11_gram681_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x81939173981091749783807387a181939173981091749783807387a18193917398109174978387a1819391739810917497839810917497839840849098408473807387a1403187a38493a37143717031 box27686_11_gram681_run0_eq (box27686_11_gram681_run32_eq)

private def box27686_11_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram681_run32 0 0 1 10 (101108986783525) false).map Grid.toRows)
private def box27686_11_gram681_left : Option (Grid 12) := box27686_11_gram681_leftRows.map Grid.ofRows
private theorem box27686_11_gram681_left_eq : splitChild? row27686Orientation.signs box27686_11_gram681_run32 0 0 1 10 (101108986783525) false = box27686_11_gram681_left := by decide +kernel

private def box27686_11_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram681_run32 0 0 1 10 (101108986783525) true).map Grid.toRows)
private def box27686_11_gram681_right : Option (Grid 12) := box27686_11_gram681_rightRows.map Grid.ofRows
private theorem box27686_11_gram681_right_eq : splitChild? row27686Orientation.signs box27686_11_gram681_run32 0 0 1 10 (101108986783525) true = box27686_11_gram681_right := by decide +kernel

private def box27686_11_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram681_left.bind (run row27686Orientation.signs 16 0x87a1879197317194917481939783917387a18190981091749783807387a19031))).map Grid.toRows)
private def box27686_11_gram682_run0 : Option (Grid 12) := box27686_11_gram682_run0Rows.map Grid.ofRows
private theorem box27686_11_gram682_run0_eq : (box27686_11_gram681_left.bind (run row27686Orientation.signs 16 0x87a1879197317194917481939783917387a18190981091749783807387a19031)) = box27686_11_gram682_run0 := by decide +kernel

private theorem box27686_11_gram682_run : box27686_11_gram681_left.bind (run row27686Orientation.signs 16 0x87a1879197317194917481939783917387a18190981091749783807387a19031) = box27686_11_gram682_run0 :=
  box27686_11_gram682_run0_eq

def box27686_11_gram682 : Tree 12 := .close 16 0x87a1879197317194917481939783917387a18190981091749783807387a19031
private theorem box27686_11_gram682_checked : box27686_11_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram682_run (by decide +kernel)

private def box27686_11_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram681_right.bind (run row27686Orientation.signs 32 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781b481a4818571a471847153718741849032709840b398b19871947094b184917481939783b183a273527391732173807387a175a18091a381408198718471a3715371973190317031849032709810b398b79471947094917481939783807387a14081849098408193917384a190318490981084a791749783807387a175a1a471))).map Grid.toRows)
private def box27686_11_gram683_run0 : Option (Grid 12) := box27686_11_gram683_run0Rows.map Grid.ofRows
private theorem box27686_11_gram683_run0_eq : (box27686_11_gram681_right.bind (run row27686Orientation.signs 32 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781b481a4818571a471847153718741849032709840b398b19871947094b184917481939783b183a273527391732173807387a175a18091a381408198718471a3715371973190317031849032709810b398b79471947094917481939783807387a14081849098408193917384a190318490981084a791749783807387a175a1a471)) = box27686_11_gram683_run0 := by decide +kernel

private def box27686_11_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram683_run0.bind (run row27686Orientation.signs 32 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781b481a4818571a471847153718741849032709840b398b19871947094b184917481939783b183a273527391732173807387a175a18091a381408198718471a371))).map Grid.toRows)
private def box27686_11_gram683_run32 : Option (Grid 12) := box27686_11_gram683_run32Rows.map Grid.ofRows
private theorem box27686_11_gram683_run32_eq : (box27686_11_gram683_run0.bind (run row27686Orientation.signs 32 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781b481a4818571a471847153718741849032709840b398b19871947094b184917481939783b183a273527391732173807387a175a18091a381408198718471a371)) = box27686_11_gram683_run32 := by decide +kernel

private def box27686_11_gram683_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram683_run32.bind (run row27686Orientation.signs 12 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781))).map Grid.toRows)
private def box27686_11_gram683_run64 : Option (Grid 12) := box27686_11_gram683_run64Rows.map Grid.ofRows
private theorem box27686_11_gram683_run64_eq : (box27686_11_gram683_run32.bind (run row27686Orientation.signs 12 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781)) = box27686_11_gram683_run64 := by decide +kernel

private theorem box27686_11_gram683_run : box27686_11_gram681_right.bind (run row27686Orientation.signs 76 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781b481a4818571a471847153718741849032709840b398b19871947094b184917481939783b183a273527391732173807387a175a18091a381408198718471a3715371973190317031849032709810b398b79471947094917481939783807387a14081849098408193917384a190318490981084a791749783807387a175a1a471) = box27686_11_gram683_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781b481a4818571a471847153718741849032709840b398b19871947094b184917481939783b183a273527391732173807387a175a18091a381408198718471a3715371973190317031849032709810b398b79471947094917481939783807387a14081849098408193917384a190318490981084a791749783807387a175a1a471 box27686_11_gram683_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781b481a4818571a471847153718741849032709840b398b19871947094b184917481939783b183a273527391732173807387a175a18091a381408198718471a371 box27686_11_gram683_run32_eq (box27686_11_gram683_run64_eq))

def box27686_11_gram683 : Tree 12 := .close 76 0xb265b584b573b2735273b753b56275a154a1b2a1ba81b781b481a4818571a471847153718741849032709840b398b19871947094b184917481939783b183a273527391732173807387a175a18091a381408198718471a3715371973190317031849032709810b398b79471947094917481939783807387a14081849098408193917384a190318490981084a791749783807387a175a1a471
private theorem box27686_11_gram683_checked : box27686_11_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram683_run (by decide +kernel)

def box27686_11_gram681 : Tree 12 := .split 40 0x81939173981091749783807387a181939173981091749783807387a18193917398109174978387a1819391739810917497839810917497839840849098408473807387a1403187a38493a37143717031 1 10 (101108986783525) box27686_11_gram682 box27686_11_gram683
private theorem box27686_11_gram681_checked : box27686_11_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram680_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram681_run box27686_11_gram681_left_eq box27686_11_gram681_right_eq box27686_11_gram682_checked box27686_11_gram683_checked

private def box27686_11_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram680_right.bind (run row27686Orientation.signs 32 0x93a8a398a987a387a974978387a1a981a481a9719871a471a371874197318490981071949174819397839173807387a1408198718471917481939783917387a1987187419731903184a084909174819397839173807387a1a08181939783917398409174978384a0849098308473807387a1a051403187a3a0735073a37143717031))).map Grid.toRows)
private def box27686_11_gram684_run0 : Option (Grid 12) := box27686_11_gram684_run0Rows.map Grid.ofRows
private theorem box27686_11_gram684_run0_eq : (box27686_11_gram680_right.bind (run row27686Orientation.signs 32 0x93a8a398a987a387a974978387a1a981a481a9719871a471a371874197318490981071949174819397839173807387a1408198718471917481939783917387a1987187419731903184a084909174819397839173807387a1a08181939783917398409174978384a0849098308473807387a1a051403187a3a0735073a37143717031)) = box27686_11_gram684_run0 := by decide +kernel

private def box27686_11_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram684_run0.bind (run row27686Orientation.signs 32 0x93a8a398a987a387a974978387a1a981a481a9719871a471a371874197318490981071949174819397839173807387a1408198718471917481939783917387a19871))).map Grid.toRows)
private def box27686_11_gram684_run32 : Option (Grid 12) := box27686_11_gram684_run32Rows.map Grid.ofRows
private theorem box27686_11_gram684_run32_eq : (box27686_11_gram684_run0.bind (run row27686Orientation.signs 32 0x93a8a398a987a387a974978387a1a981a481a9719871a471a371874197318490981071949174819397839173807387a1408198718471917481939783917387a19871)) = box27686_11_gram684_run32 := by decide +kernel

private def box27686_11_gram684_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram684_run32.bind (run row27686Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box27686_11_gram684_run64 : Option (Grid 12) := box27686_11_gram684_run64Rows.map Grid.ofRows
private theorem box27686_11_gram684_run64_eq : (box27686_11_gram684_run32.bind (run row27686Orientation.signs 1 0x93a8)) = box27686_11_gram684_run64 := by decide +kernel

private theorem box27686_11_gram684_run : box27686_11_gram680_right.bind (run row27686Orientation.signs 65 0x93a8a398a987a387a974978387a1a981a481a9719871a471a371874197318490981071949174819397839173807387a1408198718471917481939783917387a1987187419731903184a084909174819397839173807387a1a08181939783917398409174978384a0849098308473807387a1a051403187a3a0735073a37143717031) = box27686_11_gram684_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x93a8a398a987a387a974978387a1a981a481a9719871a471a371874197318490981071949174819397839173807387a1408198718471917481939783917387a1987187419731903184a084909174819397839173807387a1a08181939783917398409174978384a0849098308473807387a1a051403187a3a0735073a37143717031 box27686_11_gram684_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x93a8a398a987a387a974978387a1a981a481a9719871a471a371874197318490981071949174819397839173807387a1408198718471917481939783917387a19871 box27686_11_gram684_run32_eq (box27686_11_gram684_run64_eq))

def box27686_11_gram684 : Tree 12 := .close 65 0x93a8a398a987a387a974978387a1a981a481a9719871a471a371874197318490981071949174819397839173807387a1408198718471917481939783917387a1987187419731903184a084909174819397839173807387a1a08181939783917398409174978384a0849098308473807387a1a051403187a3a0735073a37143717031
private theorem box27686_11_gram684_checked : box27686_11_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram680_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram684_run (by decide +kernel)

def box27686_11_gram680 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (73918615040905) box27686_11_gram681 box27686_11_gram684
private theorem box27686_11_gram680_checked : box27686_11_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram678_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram680_run box27686_11_gram680_left_eq box27686_11_gram680_right_eq box27686_11_gram681_checked box27686_11_gram684_checked

def box27686_11_gram678 : Tree 12 := .split 2 0x84717031 1 10 (89453929917238) box27686_11_gram679 box27686_11_gram680
theorem box27686_11_gram678_checked : box27686_11_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram677_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram678_run box27686_11_gram678_left_eq box27686_11_gram678_right_eq box27686_11_gram679_checked box27686_11_gram680_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
