module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram649_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_10_gram650_run0 : Option (Grid 12) := box27686_10_gram650_run0Rows.map Grid.ofRows
private theorem box27686_10_gram650_run0_eq : (box27686_10_gram649_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram650_run0 := by decide +kernel

private theorem box27686_10_gram650_run : box27686_10_gram649_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram650_run0 :=
  box27686_10_gram650_run0_eq

private def box27686_10_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram650_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram650_left : Option (Grid 12) := box27686_10_gram650_leftRows.map Grid.ofRows
private theorem box27686_10_gram650_left_eq : splitChild? row27686Orientation.signs box27686_10_gram650_run0 0 0 1 10 (89047139133544) false = box27686_10_gram650_left := by decide +kernel

private def box27686_10_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram650_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram650_right : Option (Grid 12) := box27686_10_gram650_rightRows.map Grid.ofRows
private theorem box27686_10_gram650_right_eq : splitChild? row27686Orientation.signs box27686_10_gram650_run0 0 0 1 10 (89047139133544) true = box27686_10_gram650_right := by decide +kernel

private def box27686_10_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram650_left.bind (run row27686Orientation.signs 32 0x8741849098408173807387a180914081847187418490981084a79174819397839173807387a1903198109174819397839173987197319180917497839830807387a1a471))).map Grid.toRows)
private def box27686_10_gram651_run0 : Option (Grid 12) := box27686_10_gram651_run0Rows.map Grid.ofRows
private theorem box27686_10_gram651_run0_eq : (box27686_10_gram650_left.bind (run row27686Orientation.signs 32 0x8741849098408173807387a180914081847187418490981084a79174819397839173807387a1903198109174819397839173987197319180917497839830807387a1a471)) = box27686_10_gram651_run0 := by decide +kernel

private def box27686_10_gram651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram651_run0.bind (run row27686Orientation.signs 2 0x87418490))).map Grid.toRows)
private def box27686_10_gram651_run32 : Option (Grid 12) := box27686_10_gram651_run32Rows.map Grid.ofRows
private theorem box27686_10_gram651_run32_eq : (box27686_10_gram651_run0.bind (run row27686Orientation.signs 2 0x87418490)) = box27686_10_gram651_run32 := by decide +kernel

private theorem box27686_10_gram651_run : box27686_10_gram650_left.bind (run row27686Orientation.signs 34 0x8741849098408173807387a180914081847187418490981084a79174819397839173807387a1903198109174819397839173987197319180917497839830807387a1a471) = box27686_10_gram651_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8741849098408173807387a180914081847187418490981084a79174819397839173807387a1903198109174819397839173987197319180917497839830807387a1a471 box27686_10_gram651_run0_eq (box27686_10_gram651_run32_eq)

def box27686_10_gram651 : Tree 12 := .close 34 0x8741849098408173807387a180914081847187418490981084a79174819397839173807387a1903198109174819397839173987197319180917497839830807387a1a471
private theorem box27686_10_gram651_checked : box27686_10_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram650_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram651_run (by decide +kernel)

private def box27686_10_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram650_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_10_gram652_run0 : Option (Grid 12) := box27686_10_gram652_run0Rows.map Grid.ofRows
private theorem box27686_10_gram652_run0_eq : (box27686_10_gram650_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_10_gram652_run0 := by decide +kernel

private theorem box27686_10_gram652_run : box27686_10_gram650_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_10_gram652_run0 :=
  box27686_10_gram652_run0_eq

private def box27686_10_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram652_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram652_left : Option (Grid 12) := box27686_10_gram652_leftRows.map Grid.ofRows
private theorem box27686_10_gram652_left_eq : splitChild? row27686Orientation.signs box27686_10_gram652_run0 0 0 3 7 (73581334389453) false = box27686_10_gram652_left := by decide +kernel

private def box27686_10_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram652_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram652_right : Option (Grid 12) := box27686_10_gram652_rightRows.map Grid.ofRows
private theorem box27686_10_gram652_right_eq : splitChild? row27686Orientation.signs box27686_10_gram652_run0 0 0 3 7 (73581334389453) true = box27686_10_gram652_right := by decide +kernel

private def box27686_10_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram652_left.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b19381939173408184718741903184909810b39891749783807387a181939173981091749783807387a1819391739031981091749783807387a1819391739810b794917497839840849098408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_10_gram653_run0 : Option (Grid 12) := box27686_10_gram653_run0Rows.map Grid.ofRows
private theorem box27686_10_gram653_run0_eq : (box27686_10_gram652_left.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b19381939173408184718741903184909810b39891749783807387a181939173981091749783807387a1819391739031981091749783807387a1819391739810b794917497839840849098408473807387a1403187a38493a37143717031)) = box27686_10_gram653_run0 := by decide +kernel

private def box27686_10_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram653_run0.bind (run row27686Orientation.signs 30 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b19381939173408184718741903184909810b39891749783807387a18193))).map Grid.toRows)
private def box27686_10_gram653_run32 : Option (Grid 12) := box27686_10_gram653_run32Rows.map Grid.ofRows
private theorem box27686_10_gram653_run32_eq : (box27686_10_gram653_run0.bind (run row27686Orientation.signs 30 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b19381939173408184718741903184909810b39891749783807387a18193)) = box27686_10_gram653_run32 := by decide +kernel

private theorem box27686_10_gram653_run : box27686_10_gram652_left.bind (run row27686Orientation.signs 62 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b19381939173408184718741903184909810b39891749783807387a181939173981091749783807387a1819391739031981091749783807387a1819391739810b794917497839840849098408473807387a1403187a38493a37143717031) = box27686_10_gram653_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b19381939173408184718741903184909810b39891749783807387a181939173981091749783807387a1819391739031981091749783807387a1819391739810b794917497839840849098408473807387a1403187a38493a37143717031 box27686_10_gram653_run0_eq (box27686_10_gram653_run32_eq)

def box27686_10_gram653 : Tree 12 := .close 62 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b19381939173408184718741903184909810b39891749783807387a181939173981091749783807387a1819391739031981091749783807387a1819391739810b794917497839840849098408473807387a1403187a38493a37143717031
private theorem box27686_10_gram653_checked : box27686_10_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram653_run (by decide +kernel)

private def box27686_10_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram652_right.bind (run row27686Orientation.signs 32 0x91848174917387a1978198718471973184909810719491748193978391738173807387a140819871847197318731903180319174819397839173807387a19871973184909174819397839173807387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031))).map Grid.toRows)
private def box27686_10_gram654_run0 : Option (Grid 12) := box27686_10_gram654_run0Rows.map Grid.ofRows
private theorem box27686_10_gram654_run0_eq : (box27686_10_gram652_right.bind (run row27686Orientation.signs 32 0x91848174917387a1978198718471973184909810719491748193978391738173807387a140819871847197318731903180319174819397839173807387a19871973184909174819397839173807387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031)) = box27686_10_gram654_run0 := by decide +kernel

private def box27686_10_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram654_run0.bind (run row27686Orientation.signs 29 0x91848174917387a1978198718471973184909810719491748193978391738173807387a140819871847197318731903180319174819397839173))).map Grid.toRows)
private def box27686_10_gram654_run32 : Option (Grid 12) := box27686_10_gram654_run32Rows.map Grid.ofRows
private theorem box27686_10_gram654_run32_eq : (box27686_10_gram654_run0.bind (run row27686Orientation.signs 29 0x91848174917387a1978198718471973184909810719491748193978391738173807387a140819871847197318731903180319174819397839173)) = box27686_10_gram654_run32 := by decide +kernel

private theorem box27686_10_gram654_run : box27686_10_gram652_right.bind (run row27686Orientation.signs 61 0x91848174917387a1978198718471973184909810719491748193978391738173807387a140819871847197318731903180319174819397839173807387a19871973184909174819397839173807387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031) = box27686_10_gram654_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x91848174917387a1978198718471973184909810719491748193978391738173807387a140819871847197318731903180319174819397839173807387a19871973184909174819397839173807387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031 box27686_10_gram654_run0_eq (box27686_10_gram654_run32_eq)

def box27686_10_gram654 : Tree 12 := .close 61 0x91848174917387a1978198718471973184909810719491748193978391738173807387a140819871847197318731903180319174819397839173807387a19871973184909174819397839173807387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031
private theorem box27686_10_gram654_checked : box27686_10_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram654_run (by decide +kernel)

def box27686_10_gram652 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (73581334389453) box27686_10_gram653 box27686_10_gram654
private theorem box27686_10_gram652_checked : box27686_10_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram652_run box27686_10_gram652_left_eq box27686_10_gram652_right_eq box27686_10_gram653_checked box27686_10_gram654_checked

def box27686_10_gram650 : Tree 12 := .split 1 0x7031 1 10 (89047139133544) box27686_10_gram651 box27686_10_gram652
theorem box27686_10_gram650_checked : box27686_10_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram649_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram650_run box27686_10_gram650_left_eq box27686_10_gram650_right_eq box27686_10_gram651_checked box27686_10_gram652_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
