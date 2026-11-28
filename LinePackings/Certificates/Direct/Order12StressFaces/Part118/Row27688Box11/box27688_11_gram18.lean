module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds

/-! # Gram checks for row 27688 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27688_11_gram18_run : box27688_11_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram17_left

private def box27688_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram17_left 0 0 3 7 (63506969555342) false).map Grid.toRows)
private def box27688_11_gram18_left : Option (Grid 12) := box27688_11_gram18_leftRows.map Grid.ofRows
private theorem box27688_11_gram18_left_eq : splitChild? row27688Orientation.signs box27688_11_gram17_left 0 0 3 7 (63506969555342) false = box27688_11_gram18_left := by decide +kernel

private def box27688_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram17_left 0 0 3 7 (63506969555342) true).map Grid.toRows)
private def box27688_11_gram18_right : Option (Grid 12) := box27688_11_gram18_rightRows.map Grid.ofRows
private theorem box27688_11_gram18_right_eq : splitChild? row27688Orientation.signs box27688_11_gram17_left 0 0 3 7 (63506969555342) true = box27688_11_gram18_right := by decide +kernel

private theorem box27688_11_gram19_run : box27688_11_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram18_left

private def box27688_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram18_left 0 0 1 7 (-92663385251509) false).map Grid.toRows)
private def box27688_11_gram19_left : Option (Grid 12) := box27688_11_gram19_leftRows.map Grid.ofRows
private theorem box27688_11_gram19_left_eq : splitChild? row27688Orientation.signs box27688_11_gram18_left 0 0 1 7 (-92663385251509) false = box27688_11_gram19_left := by decide +kernel

private def box27688_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram18_left 0 0 1 7 (-92663385251509) true).map Grid.toRows)
private def box27688_11_gram19_right : Option (Grid 12) := box27688_11_gram19_rightRows.map Grid.ofRows
private theorem box27688_11_gram19_right_eq : splitChild? row27688Orientation.signs box27688_11_gram18_left 0 0 1 7 (-92663385251509) true = box27688_11_gram19_right := by decide +kernel

private theorem box27688_11_gram20_run : box27688_11_gram19_left.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram19_left :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram19_left

private def box27688_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram19_left 0 0 3 7 (44501469980220) false).map Grid.toRows)
private def box27688_11_gram20_left : Option (Grid 12) := box27688_11_gram20_leftRows.map Grid.ofRows
private theorem box27688_11_gram20_left_eq : splitChild? row27688Orientation.signs box27688_11_gram19_left 0 0 3 7 (44501469980220) false = box27688_11_gram20_left := by decide +kernel

private def box27688_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram19_left 0 0 3 7 (44501469980220) true).map Grid.toRows)
private def box27688_11_gram20_right : Option (Grid 12) := box27688_11_gram20_rightRows.map Grid.ofRows
private theorem box27688_11_gram20_right_eq : splitChild? row27688Orientation.signs box27688_11_gram19_left 0 0 3 7 (44501469980220) true = box27688_11_gram20_right := by decide +kernel

private theorem box27688_11_gram21_run : box27688_11_gram20_left.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram20_left :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram20_left

private def box27688_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram20_left 0 0 1 7 (-103857954392577) false).map Grid.toRows)
private def box27688_11_gram21_left : Option (Grid 12) := box27688_11_gram21_leftRows.map Grid.ofRows
private theorem box27688_11_gram21_left_eq : splitChild? row27688Orientation.signs box27688_11_gram20_left 0 0 1 7 (-103857954392577) false = box27688_11_gram21_left := by decide +kernel

private def box27688_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram20_left 0 0 1 7 (-103857954392577) true).map Grid.toRows)
private def box27688_11_gram21_right : Option (Grid 12) := box27688_11_gram21_rightRows.map Grid.ofRows
private theorem box27688_11_gram21_right_eq : splitChild? row27688Orientation.signs box27688_11_gram20_left 0 0 1 7 (-103857954392577) true = box27688_11_gram21_right := by decide +kernel

private def box27688_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram21_left.bind (run row27688Orientation.signs 8 0xb1939173b39797404031437182717031))).map Grid.toRows)
private def box27688_11_gram22_run0 : Option (Grid 12) := box27688_11_gram22_run0Rows.map Grid.ofRows
private theorem box27688_11_gram22_run0_eq : (box27688_11_gram21_left.bind (run row27688Orientation.signs 8 0xb1939173b39797404031437182717031)) = box27688_11_gram22_run0 := by decide +kernel

private theorem box27688_11_gram22_run : box27688_11_gram21_left.bind (run row27688Orientation.signs 8 0xb1939173b39797404031437182717031) = box27688_11_gram22_run0 :=
  box27688_11_gram22_run0_eq

private def box27688_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram22_run0 0 0 3 7 (34998720192659) false).map Grid.toRows)
private def box27688_11_gram22_left : Option (Grid 12) := box27688_11_gram22_leftRows.map Grid.ofRows
private theorem box27688_11_gram22_left_eq : splitChild? row27688Orientation.signs box27688_11_gram22_run0 0 0 3 7 (34998720192659) false = box27688_11_gram22_left := by decide +kernel

private def box27688_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram22_run0 0 0 3 7 (34998720192659) true).map Grid.toRows)
private def box27688_11_gram22_right : Option (Grid 12) := box27688_11_gram22_rightRows.map Grid.ofRows
private theorem box27688_11_gram22_right_eq : splitChild? row27688Orientation.signs box27688_11_gram22_run0 0 0 3 7 (34998720192659) true = box27688_11_gram22_right := by decide +kernel

private def box27688_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram22_left.bind (run row27688Orientation.signs 12 0xb397b173a17354819740b397a387b5738473907343717031))).map Grid.toRows)
private def box27688_11_gram23_run0 : Option (Grid 12) := box27688_11_gram23_run0Rows.map Grid.ofRows
private theorem box27688_11_gram23_run0_eq : (box27688_11_gram22_left.bind (run row27688Orientation.signs 12 0xb397b173a17354819740b397a387b5738473907343717031)) = box27688_11_gram23_run0 := by decide +kernel

private theorem box27688_11_gram23_run : box27688_11_gram22_left.bind (run row27688Orientation.signs 12 0xb397b173a17354819740b397a387b5738473907343717031) = box27688_11_gram23_run0 :=
  box27688_11_gram23_run0_eq

private def box27688_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram23_run0 0 0 1 7 (-109455238963111) false).map Grid.toRows)
private def box27688_11_gram23_left : Option (Grid 12) := box27688_11_gram23_leftRows.map Grid.ofRows
private theorem box27688_11_gram23_left_eq : splitChild? row27688Orientation.signs box27688_11_gram23_run0 0 0 1 7 (-109455238963111) false = box27688_11_gram23_left := by decide +kernel

private def box27688_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram23_run0 0 0 1 7 (-109455238963111) true).map Grid.toRows)
private def box27688_11_gram23_right : Option (Grid 12) := box27688_11_gram23_rightRows.map Grid.ofRows
private theorem box27688_11_gram23_right_eq : splitChild? row27688Orientation.signs box27688_11_gram23_run0 0 0 1 7 (-109455238963111) true = box27688_11_gram23_right := by decide +kernel

private def box27688_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram23_left.bind (run row27688Orientation.signs 18 0x71b991b7b1a5b1739173a15252b6b2732173b571b37132709740b1a575a3b17375a17031))).map Grid.toRows)
private def box27688_11_gram24_run0 : Option (Grid 12) := box27688_11_gram24_run0Rows.map Grid.ofRows
private theorem box27688_11_gram24_run0_eq : (box27688_11_gram23_left.bind (run row27688Orientation.signs 18 0x71b991b7b1a5b1739173a15252b6b2732173b571b37132709740b1a575a3b17375a17031)) = box27688_11_gram24_run0 := by decide +kernel

private theorem box27688_11_gram24_run : box27688_11_gram23_left.bind (run row27688Orientation.signs 18 0x71b991b7b1a5b1739173a15252b6b2732173b571b37132709740b1a575a3b17375a17031) = box27688_11_gram24_run0 :=
  box27688_11_gram24_run0_eq

def box27688_11_gram24 : Tree 12 := .close 18 0x71b991b7b1a5b1739173a15252b6b2732173b571b37132709740b1a575a3b17375a17031
private theorem box27688_11_gram24_checked : box27688_11_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram24_run (by decide +kernel)

private def box27688_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram23_right.bind (run row27688Orientation.signs 19 0xa152a251a28752b6b273827352732173b571b3713270a187b1a575a3b173a173b57175417031))).map Grid.toRows)
private def box27688_11_gram25_run0 : Option (Grid 12) := box27688_11_gram25_run0Rows.map Grid.ofRows
private theorem box27688_11_gram25_run0_eq : (box27688_11_gram23_right.bind (run row27688Orientation.signs 19 0xa152a251a28752b6b273827352732173b571b3713270a187b1a575a3b173a173b57175417031)) = box27688_11_gram25_run0 := by decide +kernel

private theorem box27688_11_gram25_run : box27688_11_gram23_right.bind (run row27688Orientation.signs 19 0xa152a251a28752b6b273827352732173b571b3713270a187b1a575a3b173a173b57175417031) = box27688_11_gram25_run0 :=
  box27688_11_gram25_run0_eq

def box27688_11_gram25 : Tree 12 := .close 19 0xa152a251a28752b6b273827352732173b571b3713270a187b1a575a3b173a173b57175417031
private theorem box27688_11_gram25_checked : box27688_11_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram25_run (by decide +kernel)

def box27688_11_gram23 : Tree 12 := .split 12 0xb397b173a17354819740b397a387b5738473907343717031 1 7 (-109455238963111) box27688_11_gram24 box27688_11_gram25
private theorem box27688_11_gram23_checked : box27688_11_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram23_run box27688_11_gram23_left_eq box27688_11_gram23_right_eq box27688_11_gram24_checked box27688_11_gram25_checked

private def box27688_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram22_right.bind (run row27688Orientation.signs 16 0x52b6b265b573b273b3975287b37575a3b573827332709740a387327175317031))).map Grid.toRows)
private def box27688_11_gram26_run0 : Option (Grid 12) := box27688_11_gram26_run0Rows.map Grid.ofRows
private theorem box27688_11_gram26_run0_eq : (box27688_11_gram22_right.bind (run row27688Orientation.signs 16 0x52b6b265b573b273b3975287b37575a3b573827332709740a387327175317031)) = box27688_11_gram26_run0 := by decide +kernel

private theorem box27688_11_gram26_run : box27688_11_gram22_right.bind (run row27688Orientation.signs 16 0x52b6b265b573b273b3975287b37575a3b573827332709740a387327175317031) = box27688_11_gram26_run0 :=
  box27688_11_gram26_run0_eq

def box27688_11_gram26 : Tree 12 := .close 16 0x52b6b265b573b273b3975287b37575a3b573827332709740a387327175317031
private theorem box27688_11_gram26_checked : box27688_11_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram26_run (by decide +kernel)

def box27688_11_gram22 : Tree 12 := .split 8 0xb1939173b39797404031437182717031 3 7 (34998720192659) box27688_11_gram23 box27688_11_gram26
private theorem box27688_11_gram22_checked : box27688_11_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram22_run box27688_11_gram22_left_eq box27688_11_gram22_right_eq box27688_11_gram23_checked box27688_11_gram26_checked

private def box27688_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram21_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_11_gram27_run0 : Option (Grid 12) := box27688_11_gram27_run0Rows.map Grid.ofRows
private theorem box27688_11_gram27_run0_eq : (box27688_11_gram21_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_11_gram27_run0 := by decide +kernel

private theorem box27688_11_gram27_run : box27688_11_gram21_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_11_gram27_run0 :=
  box27688_11_gram27_run0_eq

private def box27688_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram27_run0 0 0 3 7 (34998720192659) false).map Grid.toRows)
private def box27688_11_gram27_left : Option (Grid 12) := box27688_11_gram27_leftRows.map Grid.ofRows
private theorem box27688_11_gram27_left_eq : splitChild? row27688Orientation.signs box27688_11_gram27_run0 0 0 3 7 (34998720192659) false = box27688_11_gram27_left := by decide +kernel

private def box27688_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram27_run0 0 0 3 7 (34998720192659) true).map Grid.toRows)
private def box27688_11_gram27_right : Option (Grid 12) := box27688_11_gram27_rightRows.map Grid.ofRows
private theorem box27688_11_gram27_right_eq : splitChild? row27688Orientation.signs box27688_11_gram27_run0 0 0 3 7 (34998720192659) true = box27688_11_gram27_right := by decide +kernel

private def box27688_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram27_left.bind (run row27688Orientation.signs 32 0x52b6b2735273b571b3715371b1a575a37532b571537152b6b273b1737532b571b37152b6b1a5b273b173b5717532b371b39752b6b1a5b273b173b57197407532b39752b6b573b273b17390737532b371974052b6b1a5b573b273b1739073b397b19352739740a287b37575a38273a1732173907375a1403132709740a387a1878173914343717031))).map Grid.toRows)
private def box27688_11_gram28_run0 : Option (Grid 12) := box27688_11_gram28_run0Rows.map Grid.ofRows
private theorem box27688_11_gram28_run0_eq : (box27688_11_gram27_left.bind (run row27688Orientation.signs 32 0x52b6b2735273b571b3715371b1a575a37532b571537152b6b273b1737532b571b37152b6b1a5b273b173b5717532b371b39752b6b1a5b273b173b57197407532b39752b6b573b273b17390737532b371974052b6b1a5b573b273b1739073b397b19352739740a287b37575a38273a1732173907375a1403132709740a387a1878173914343717031)) = box27688_11_gram28_run0 := by decide +kernel

private def box27688_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram28_run0.bind (run row27688Orientation.signs 32 0x52b6b2735273b571b3715371b1a575a37532b571537152b6b273b1737532b571b37152b6b1a5b273b173b5717532b371b39752b6b1a5b273b173b57197407532b39752b6b573b273))).map Grid.toRows)
private def box27688_11_gram28_run32 : Option (Grid 12) := box27688_11_gram28_run32Rows.map Grid.ofRows
private theorem box27688_11_gram28_run32_eq : (box27688_11_gram28_run0.bind (run row27688Orientation.signs 32 0x52b6b2735273b571b3715371b1a575a37532b571537152b6b273b1737532b571b37152b6b1a5b273b173b5717532b371b39752b6b1a5b273b173b57197407532b39752b6b573b273)) = box27688_11_gram28_run32 := by decide +kernel

private def box27688_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram28_run32.bind (run row27688Orientation.signs 4 0x52b6b2735273b571))).map Grid.toRows)
private def box27688_11_gram28_run64 : Option (Grid 12) := box27688_11_gram28_run64Rows.map Grid.ofRows
private theorem box27688_11_gram28_run64_eq : (box27688_11_gram28_run32.bind (run row27688Orientation.signs 4 0x52b6b2735273b571)) = box27688_11_gram28_run64 := by decide +kernel

private theorem box27688_11_gram28_run : box27688_11_gram27_left.bind (run row27688Orientation.signs 68 0x52b6b2735273b571b3715371b1a575a37532b571537152b6b273b1737532b571b37152b6b1a5b273b173b5717532b371b39752b6b1a5b273b173b57197407532b39752b6b573b273b17390737532b371974052b6b1a5b573b273b1739073b397b19352739740a287b37575a38273a1732173907375a1403132709740a387a1878173914343717031) = box27688_11_gram28_run64 :=
  run_from_eq row27688Orientation.signs 32 36 0x52b6b2735273b571b3715371b1a575a37532b571537152b6b273b1737532b571b37152b6b1a5b273b173b5717532b371b39752b6b1a5b273b173b57197407532b39752b6b573b273b17390737532b371974052b6b1a5b573b273b1739073b397b19352739740a287b37575a38273a1732173907375a1403132709740a387a1878173914343717031 box27688_11_gram28_run0_eq (run_from_eq row27688Orientation.signs 32 4 0x52b6b2735273b571b3715371b1a575a37532b571537152b6b273b1737532b571b37152b6b1a5b273b173b5717532b371b39752b6b1a5b273b173b57197407532b39752b6b573b273 box27688_11_gram28_run32_eq (box27688_11_gram28_run64_eq))

private def box27688_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram28_run64 0 0 1 7 (-98260669822043) false).map Grid.toRows)
private def box27688_11_gram28_left : Option (Grid 12) := box27688_11_gram28_leftRows.map Grid.ofRows
private theorem box27688_11_gram28_left_eq : splitChild? row27688Orientation.signs box27688_11_gram28_run64 0 0 1 7 (-98260669822043) false = box27688_11_gram28_left := by decide +kernel

private def box27688_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram28_run64 0 0 1 7 (-98260669822043) true).map Grid.toRows)
private def box27688_11_gram28_right : Option (Grid 12) := box27688_11_gram28_rightRows.map Grid.ofRows
private theorem box27688_11_gram28_right_eq : splitChild? row27688Orientation.signs box27688_11_gram28_run64 0 0 1 7 (-98260669822043) true = box27688_11_gram28_right := by decide +kernel

private def box27688_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram28_left.bind (run row27688Orientation.signs 32 0xb1a7b194b793b4939143a152b471b3719740914043b9b397b197a28752b6b1a5b273827352739073a15275a1b571b471b371403132709740a18752b6b1a591439043a1527532b57143717031))).map Grid.toRows)
private def box27688_11_gram29_run0 : Option (Grid 12) := box27688_11_gram29_run0Rows.map Grid.ofRows
private theorem box27688_11_gram29_run0_eq : (box27688_11_gram28_left.bind (run row27688Orientation.signs 32 0xb1a7b194b793b4939143a152b471b3719740914043b9b397b197a28752b6b1a5b273827352739073a15275a1b571b471b371403132709740a18752b6b1a591439043a1527532b57143717031)) = box27688_11_gram29_run0 := by decide +kernel

private def box27688_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram29_run0.bind (run row27688Orientation.signs 6 0xb1a7b194b793b4939143a152))).map Grid.toRows)
private def box27688_11_gram29_run32 : Option (Grid 12) := box27688_11_gram29_run32Rows.map Grid.ofRows
private theorem box27688_11_gram29_run32_eq : (box27688_11_gram29_run0.bind (run row27688Orientation.signs 6 0xb1a7b194b793b4939143a152)) = box27688_11_gram29_run32 := by decide +kernel

private theorem box27688_11_gram29_run : box27688_11_gram28_left.bind (run row27688Orientation.signs 38 0xb1a7b194b793b4939143a152b471b3719740914043b9b397b197a28752b6b1a5b273827352739073a15275a1b571b471b371403132709740a18752b6b1a591439043a1527532b57143717031) = box27688_11_gram29_run32 :=
  run_from_eq row27688Orientation.signs 32 6 0xb1a7b194b793b4939143a152b471b3719740914043b9b397b197a28752b6b1a5b273827352739073a15275a1b571b471b371403132709740a18752b6b1a591439043a1527532b57143717031 box27688_11_gram29_run0_eq (box27688_11_gram29_run32_eq)

def box27688_11_gram29 : Tree 12 := .close 38 0xb1a7b194b793b4939143a152b471b3719740914043b9b397b197a28752b6b1a5b273827352739073a15275a1b571b471b371403132709740a18752b6b1a591439043a1527532b57143717031
private theorem box27688_11_gram29_checked : box27688_11_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram29_run (by decide +kernel)

private def box27688_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram28_right.bind (run row27688Orientation.signs 27 0x7152753275a1532152b621a5a175b265b2735273753275a1b571b37153713270a18752b6b1a575a3b273b173a152b571b37153717031))).map Grid.toRows)
private def box27688_11_gram30_run0 : Option (Grid 12) := box27688_11_gram30_run0Rows.map Grid.ofRows
private theorem box27688_11_gram30_run0_eq : (box27688_11_gram28_right.bind (run row27688Orientation.signs 27 0x7152753275a1532152b621a5a175b265b2735273753275a1b571b37153713270a18752b6b1a575a3b273b173a152b571b37153717031)) = box27688_11_gram30_run0 := by decide +kernel

private theorem box27688_11_gram30_run : box27688_11_gram28_right.bind (run row27688Orientation.signs 27 0x7152753275a1532152b621a5a175b265b2735273753275a1b571b37153713270a18752b6b1a575a3b273b173a152b571b37153717031) = box27688_11_gram30_run0 :=
  box27688_11_gram30_run0_eq

def box27688_11_gram30 : Tree 12 := .close 27 0x7152753275a1532152b621a5a175b265b2735273753275a1b571b37153713270a18752b6b1a575a3b273b173a152b571b37153717031
private theorem box27688_11_gram30_checked : box27688_11_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram30_run (by decide +kernel)

def box27688_11_gram28 : Tree 12 := .split 68 0x52b6b2735273b571b3715371b1a575a37532b571537152b6b273b1737532b571b37152b6b1a5b273b173b5717532b371b39752b6b1a5b273b173b57197407532b39752b6b573b273b17390737532b371974052b6b1a5b573b273b1739073b397b19352739740a287b37575a38273a1732173907375a1403132709740a387a1878173914343717031 1 7 (-98260669822043) box27688_11_gram29 box27688_11_gram30
private theorem box27688_11_gram28_checked : box27688_11_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram28_run box27688_11_gram28_left_eq box27688_11_gram28_right_eq box27688_11_gram29_checked box27688_11_gram30_checked

private def box27688_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram27_right.bind (run row27688Orientation.signs 15 0x52b6b265b573b27352735371b397b37575a3974040313270a38743717031))).map Grid.toRows)
private def box27688_11_gram31_run0 : Option (Grid 12) := box27688_11_gram31_run0Rows.map Grid.ofRows
private theorem box27688_11_gram31_run0_eq : (box27688_11_gram27_right.bind (run row27688Orientation.signs 15 0x52b6b265b573b27352735371b397b37575a3974040313270a38743717031)) = box27688_11_gram31_run0 := by decide +kernel

private theorem box27688_11_gram31_run : box27688_11_gram27_right.bind (run row27688Orientation.signs 15 0x52b6b265b573b27352735371b397b37575a3974040313270a38743717031) = box27688_11_gram31_run0 :=
  box27688_11_gram31_run0_eq

def box27688_11_gram31 : Tree 12 := .close 15 0x52b6b265b573b27352735371b397b37575a3974040313270a38743717031
private theorem box27688_11_gram31_checked : box27688_11_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram31_run (by decide +kernel)

def box27688_11_gram27 : Tree 12 := .split 2 0x40314371 3 7 (34998720192659) box27688_11_gram28 box27688_11_gram31
private theorem box27688_11_gram27_checked : box27688_11_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram27_run box27688_11_gram27_left_eq box27688_11_gram27_right_eq box27688_11_gram28_checked box27688_11_gram31_checked

def box27688_11_gram21 : Tree 12 := .split 0 0x0 1 7 (-103857954392577) box27688_11_gram22 box27688_11_gram27
private theorem box27688_11_gram21_checked : box27688_11_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram21_run box27688_11_gram21_left_eq box27688_11_gram21_right_eq box27688_11_gram22_checked box27688_11_gram27_checked

private def box27688_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram20_right.bind (run row27688Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27688_11_gram32_run0 : Option (Grid 12) := box27688_11_gram32_run0Rows.map Grid.ofRows
private theorem box27688_11_gram32_run0_eq : (box27688_11_gram20_right.bind (run row27688Orientation.signs 2 0x75a3a387)) = box27688_11_gram32_run0 := by decide +kernel

private theorem box27688_11_gram32_run : box27688_11_gram20_right.bind (run row27688Orientation.signs 2 0x75a3a387) = box27688_11_gram32_run0 :=
  box27688_11_gram32_run0_eq

private def box27688_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram32_run0 0 0 1 7 (-103857954392577) false).map Grid.toRows)
private def box27688_11_gram32_left : Option (Grid 12) := box27688_11_gram32_leftRows.map Grid.ofRows
private theorem box27688_11_gram32_left_eq : splitChild? row27688Orientation.signs box27688_11_gram32_run0 0 0 1 7 (-103857954392577) false = box27688_11_gram32_left := by decide +kernel

private def box27688_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram32_run0 0 0 1 7 (-103857954392577) true).map Grid.toRows)
private def box27688_11_gram32_right : Option (Grid 12) := box27688_11_gram32_rightRows.map Grid.ofRows
private theorem box27688_11_gram32_right_eq : splitChild? row27688Orientation.signs box27688_11_gram32_run0 0 0 1 7 (-103857954392577) true = box27688_11_gram32_right := by decide +kernel

private def box27688_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram32_left.bind (run row27688Orientation.signs 10 0x87a57583857373a885a7a37575a3537173517531))).map Grid.toRows)
private def box27688_11_gram33_run0 : Option (Grid 12) := box27688_11_gram33_run0Rows.map Grid.ofRows
private theorem box27688_11_gram33_run0_eq : (box27688_11_gram32_left.bind (run row27688Orientation.signs 10 0x87a57583857373a885a7a37575a3537173517531)) = box27688_11_gram33_run0 := by decide +kernel

private theorem box27688_11_gram33_run : box27688_11_gram32_left.bind (run row27688Orientation.signs 10 0x87a57583857373a885a7a37575a3537173517531) = box27688_11_gram33_run0 :=
  box27688_11_gram33_run0_eq

def box27688_11_gram33 : Tree 12 := .close 10 0x87a57583857373a885a7a37575a3537173517531
private theorem box27688_11_gram33_checked : box27688_11_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram33_run (by decide +kernel)

private def box27688_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram32_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_11_gram34_run0 : Option (Grid 12) := box27688_11_gram34_run0Rows.map Grid.ofRows
private theorem box27688_11_gram34_run0_eq : (box27688_11_gram32_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_11_gram34_run0 := by decide +kernel

private theorem box27688_11_gram34_run : box27688_11_gram32_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_11_gram34_run0 :=
  box27688_11_gram34_run0_eq

private def box27688_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram34_run0 0 0 3 7 (54004219767781) false).map Grid.toRows)
private def box27688_11_gram34_left : Option (Grid 12) := box27688_11_gram34_leftRows.map Grid.ofRows
private theorem box27688_11_gram34_left_eq : splitChild? row27688Orientation.signs box27688_11_gram34_run0 0 0 3 7 (54004219767781) false = box27688_11_gram34_left := by decide +kernel

private def box27688_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram34_run0 0 0 3 7 (54004219767781) true).map Grid.toRows)
private def box27688_11_gram34_right : Option (Grid 12) := box27688_11_gram34_rightRows.map Grid.ofRows
private theorem box27688_11_gram34_right_eq : splitChild? row27688Orientation.signs box27688_11_gram34_run0 0 0 3 7 (54004219767781) true = box27688_11_gram34_right := by decide +kernel

private def box27688_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram34_left.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b397b37575a3537132709740a3877031))).map Grid.toRows)
private def box27688_11_gram35_run0 : Option (Grid 12) := box27688_11_gram35_run0Rows.map Grid.ofRows
private theorem box27688_11_gram35_run0_eq : (box27688_11_gram34_left.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b397b37575a3537132709740a3877031)) = box27688_11_gram35_run0 := by decide +kernel

private theorem box27688_11_gram35_run : box27688_11_gram34_left.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b397b37575a3537132709740a3877031) = box27688_11_gram35_run0 :=
  box27688_11_gram35_run0_eq

def box27688_11_gram35 : Tree 12 := .close 12 0x52b6b573b2735273b397b37575a3537132709740a3877031
private theorem box27688_11_gram35_checked : box27688_11_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram35_run (by decide +kernel)

private def box27688_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram34_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531))).map Grid.toRows)
private def box27688_11_gram36_run0 : Option (Grid 12) := box27688_11_gram36_run0Rows.map Grid.ofRows
private theorem box27688_11_gram36_run0_eq : (box27688_11_gram34_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531)) = box27688_11_gram36_run0 := by decide +kernel

private theorem box27688_11_gram36_run : box27688_11_gram34_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531) = box27688_11_gram36_run0 :=
  box27688_11_gram36_run0_eq

def box27688_11_gram36 : Tree 12 := .close 4 0x73a553a7a3877531
private theorem box27688_11_gram36_checked : box27688_11_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram36_run (by decide +kernel)

def box27688_11_gram34 : Tree 12 := .split 2 0x40314371 3 7 (54004219767781) box27688_11_gram35 box27688_11_gram36
private theorem box27688_11_gram34_checked : box27688_11_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram34_run box27688_11_gram34_left_eq box27688_11_gram34_right_eq box27688_11_gram35_checked box27688_11_gram36_checked

def box27688_11_gram32 : Tree 12 := .split 2 0x75a3a387 1 7 (-103857954392577) box27688_11_gram33 box27688_11_gram34
private theorem box27688_11_gram32_checked : box27688_11_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram32_run box27688_11_gram32_left_eq box27688_11_gram32_right_eq box27688_11_gram33_checked box27688_11_gram34_checked

def box27688_11_gram20 : Tree 12 := .split 0 0x0 3 7 (44501469980220) box27688_11_gram21 box27688_11_gram32
private theorem box27688_11_gram20_checked : box27688_11_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram20_run box27688_11_gram20_left_eq box27688_11_gram20_right_eq box27688_11_gram21_checked box27688_11_gram32_checked

private theorem box27688_11_gram37_run : box27688_11_gram19_right.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram19_right :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram19_right

private def box27688_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram19_right 0 0 3 7 (44501469980220) false).map Grid.toRows)
private def box27688_11_gram37_left : Option (Grid 12) := box27688_11_gram37_leftRows.map Grid.ofRows
private theorem box27688_11_gram37_left_eq : splitChild? row27688Orientation.signs box27688_11_gram19_right 0 0 3 7 (44501469980220) false = box27688_11_gram37_left := by decide +kernel

private def box27688_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram19_right 0 0 3 7 (44501469980220) true).map Grid.toRows)
private def box27688_11_gram37_right : Option (Grid 12) := box27688_11_gram37_rightRows.map Grid.ofRows
private theorem box27688_11_gram37_right_eq : splitChild? row27688Orientation.signs box27688_11_gram19_right 0 0 3 7 (44501469980220) true = box27688_11_gram37_right := by decide +kernel

private def box27688_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram37_left.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27688_11_gram38_run0 : Option (Grid 12) := box27688_11_gram38_run0Rows.map Grid.ofRows
private theorem box27688_11_gram38_run0_eq : (box27688_11_gram37_left.bind (run row27688Orientation.signs 1 0xa387)) = box27688_11_gram38_run0 := by decide +kernel

private theorem box27688_11_gram38_run : box27688_11_gram37_left.bind (run row27688Orientation.signs 1 0xa387) = box27688_11_gram38_run0 :=
  box27688_11_gram38_run0_eq

private def box27688_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram38_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27688_11_gram38_left : Option (Grid 12) := box27688_11_gram38_leftRows.map Grid.ofRows
private theorem box27688_11_gram38_left_eq : splitChild? row27688Orientation.signs box27688_11_gram38_run0 0 0 1 7 (-81468816110441) false = box27688_11_gram38_left := by decide +kernel

private def box27688_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram38_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27688_11_gram38_right : Option (Grid 12) := box27688_11_gram38_rightRows.map Grid.ofRows
private theorem box27688_11_gram38_right_eq : splitChild? row27688Orientation.signs box27688_11_gram38_run0 0 0 1 7 (-81468816110441) true = box27688_11_gram38_right := by decide +kernel

private def box27688_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram38_left.bind (run row27688Orientation.signs 3 0x75a375a1a187))).map Grid.toRows)
private def box27688_11_gram39_run0 : Option (Grid 12) := box27688_11_gram39_run0Rows.map Grid.ofRows
private theorem box27688_11_gram39_run0_eq : (box27688_11_gram38_left.bind (run row27688Orientation.signs 3 0x75a375a1a187)) = box27688_11_gram39_run0 := by decide +kernel

private theorem box27688_11_gram39_run : box27688_11_gram38_left.bind (run row27688Orientation.signs 3 0x75a375a1a187) = box27688_11_gram39_run0 :=
  box27688_11_gram39_run0_eq

private def box27688_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram39_run0 0 0 3 7 (34998720192659) false).map Grid.toRows)
private def box27688_11_gram39_left : Option (Grid 12) := box27688_11_gram39_leftRows.map Grid.ofRows
private theorem box27688_11_gram39_left_eq : splitChild? row27688Orientation.signs box27688_11_gram39_run0 0 0 3 7 (34998720192659) false = box27688_11_gram39_left := by decide +kernel

private def box27688_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram39_run0 0 0 3 7 (34998720192659) true).map Grid.toRows)
private def box27688_11_gram39_right : Option (Grid 12) := box27688_11_gram39_rightRows.map Grid.ofRows
private theorem box27688_11_gram39_right_eq : splitChild? row27688Orientation.signs box27688_11_gram39_run0 0 0 3 7 (34998720192659) true = box27688_11_gram39_right := by decide +kernel

private def box27688_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram39_left.bind (run row27688Orientation.signs 13 0xb173b371b1a5b573a17375814031b0a7a387a087817343717031))).map Grid.toRows)
private def box27688_11_gram40_run0 : Option (Grid 12) := box27688_11_gram40_run0Rows.map Grid.ofRows
private theorem box27688_11_gram40_run0_eq : (box27688_11_gram39_left.bind (run row27688Orientation.signs 13 0xb173b371b1a5b573a17375814031b0a7a387a087817343717031)) = box27688_11_gram40_run0 := by decide +kernel

private theorem box27688_11_gram40_run : box27688_11_gram39_left.bind (run row27688Orientation.signs 13 0xb173b371b1a5b573a17375814031b0a7a387a087817343717031) = box27688_11_gram40_run0 :=
  box27688_11_gram40_run0_eq

private def box27688_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram40_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27688_11_gram40_left : Option (Grid 12) := box27688_11_gram40_leftRows.map Grid.ofRows
private theorem box27688_11_gram40_left_eq : splitChild? row27688Orientation.signs box27688_11_gram40_run0 0 0 1 7 (-87066100680975) false = box27688_11_gram40_left := by decide +kernel

private def box27688_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram40_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27688_11_gram40_right : Option (Grid 12) := box27688_11_gram40_rightRows.map Grid.ofRows
private theorem box27688_11_gram40_right_eq : splitChild? row27688Orientation.signs box27688_11_gram40_run0 0 0 1 7 (-87066100680975) true = box27688_11_gram40_right := by decide +kernel

private def box27688_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram40_left.bind (run row27688Orientation.signs 32 0xa521a18752b671a521a5b273a1527532b57153717521b39752b6b193b573b273b371537197409140b397b197a287b1a5b39482735273217375a1b57197414031b490327097409140a187b493a173b07391439043b37143717031))).map Grid.toRows)
private def box27688_11_gram41_run0 : Option (Grid 12) := box27688_11_gram41_run0Rows.map Grid.ofRows
private theorem box27688_11_gram41_run0_eq : (box27688_11_gram40_left.bind (run row27688Orientation.signs 32 0xa521a18752b671a521a5b273a1527532b57153717521b39752b6b193b573b273b371537197409140b397b197a287b1a5b39482735273217375a1b57197414031b490327097409140a187b493a173b07391439043b37143717031)) = box27688_11_gram41_run0 := by decide +kernel

private def box27688_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram41_run0.bind (run row27688Orientation.signs 13 0xa521a18752b671a521a5b273a1527532b57153717521b39752b6))).map Grid.toRows)
private def box27688_11_gram41_run32 : Option (Grid 12) := box27688_11_gram41_run32Rows.map Grid.ofRows
private theorem box27688_11_gram41_run32_eq : (box27688_11_gram41_run0.bind (run row27688Orientation.signs 13 0xa521a18752b671a521a5b273a1527532b57153717521b39752b6)) = box27688_11_gram41_run32 := by decide +kernel

private theorem box27688_11_gram41_run : box27688_11_gram40_left.bind (run row27688Orientation.signs 45 0xa521a18752b671a521a5b273a1527532b57153717521b39752b6b193b573b273b371537197409140b397b197a287b1a5b39482735273217375a1b57197414031b490327097409140a187b493a173b07391439043b37143717031) = box27688_11_gram41_run32 :=
  run_from_eq row27688Orientation.signs 32 13 0xa521a18752b671a521a5b273a1527532b57153717521b39752b6b193b573b273b371537197409140b397b197a287b1a5b39482735273217375a1b57197414031b490327097409140a187b493a173b07391439043b37143717031 box27688_11_gram41_run0_eq (box27688_11_gram41_run32_eq)

def box27688_11_gram41 : Tree 12 := .close 45 0xa521a18752b671a521a5b273a1527532b57153717521b39752b6b193b573b273b371537197409140b397b197a287b1a5b39482735273217375a1b57197414031b490327097409140a187b493a173b07391439043b37143717031
private theorem box27688_11_gram41_checked : box27688_11_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram41_run (by decide +kernel)

private def box27688_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram40_right.bind (run row27688Orientation.signs 32 0xa152a25152b6b573b273b371b397b1979740a287b1a5b394827352732173904375a153714031b49082703270a187b4938173b0738073914390437581b571b37143717031))).map Grid.toRows)
private def box27688_11_gram42_run0 : Option (Grid 12) := box27688_11_gram42_run0Rows.map Grid.ofRows
private theorem box27688_11_gram42_run0_eq : (box27688_11_gram40_right.bind (run row27688Orientation.signs 32 0xa152a25152b6b573b273b371b397b1979740a287b1a5b394827352732173904375a153714031b49082703270a187b4938173b0738073914390437581b571b37143717031)) = box27688_11_gram42_run0 := by decide +kernel

private def box27688_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram42_run0.bind (run row27688Orientation.signs 2 0xa152a251))).map Grid.toRows)
private def box27688_11_gram42_run32 : Option (Grid 12) := box27688_11_gram42_run32Rows.map Grid.ofRows
private theorem box27688_11_gram42_run32_eq : (box27688_11_gram42_run0.bind (run row27688Orientation.signs 2 0xa152a251)) = box27688_11_gram42_run32 := by decide +kernel

private theorem box27688_11_gram42_run : box27688_11_gram40_right.bind (run row27688Orientation.signs 34 0xa152a25152b6b573b273b371b397b1979740a287b1a5b394827352732173904375a153714031b49082703270a187b4938173b0738073914390437581b571b37143717031) = box27688_11_gram42_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0xa152a25152b6b573b273b371b397b1979740a287b1a5b394827352732173904375a153714031b49082703270a187b4938173b0738073914390437581b571b37143717031 box27688_11_gram42_run0_eq (box27688_11_gram42_run32_eq)

def box27688_11_gram42 : Tree 12 := .close 34 0xa152a25152b6b573b273b371b397b1979740a287b1a5b394827352732173904375a153714031b49082703270a187b4938173b0738073914390437581b571b37143717031
private theorem box27688_11_gram42_checked : box27688_11_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram42_run (by decide +kernel)

def box27688_11_gram40 : Tree 12 := .split 13 0xb173b371b1a5b573a17375814031b0a7a387a087817343717031 1 7 (-87066100680975) box27688_11_gram41 box27688_11_gram42
private theorem box27688_11_gram40_checked : box27688_11_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram40_run box27688_11_gram40_left_eq box27688_11_gram40_right_eq box27688_11_gram41_checked box27688_11_gram42_checked

private def box27688_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram39_right.bind (run row27688Orientation.signs 8 0xb3a9b1a5a973b5734031b1a7a3874371))).map Grid.toRows)
private def box27688_11_gram43_run0 : Option (Grid 12) := box27688_11_gram43_run0Rows.map Grid.ofRows
private theorem box27688_11_gram43_run0_eq : (box27688_11_gram39_right.bind (run row27688Orientation.signs 8 0xb3a9b1a5a973b5734031b1a7a3874371)) = box27688_11_gram43_run0 := by decide +kernel

private theorem box27688_11_gram43_run : box27688_11_gram39_right.bind (run row27688Orientation.signs 8 0xb3a9b1a5a973b5734031b1a7a3874371) = box27688_11_gram43_run0 :=
  box27688_11_gram43_run0_eq

private def box27688_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram43_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27688_11_gram43_left : Option (Grid 12) := box27688_11_gram43_leftRows.map Grid.ofRows
private theorem box27688_11_gram43_left_eq : splitChild? row27688Orientation.signs box27688_11_gram43_run0 0 0 1 7 (-87066100680975) false = box27688_11_gram43_left := by decide +kernel

private def box27688_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram43_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27688_11_gram43_right : Option (Grid 12) := box27688_11_gram43_rightRows.map Grid.ofRows
private theorem box27688_11_gram43_right_eq : splitChild? row27688Orientation.signs box27688_11_gram43_run0 0 0 1 7 (-87066100680975) true = box27688_11_gram43_right := by decide +kernel

private def box27688_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram43_left.bind (run row27688Orientation.signs 9 0x52b6b573b2735273b39775a3327097407031))).map Grid.toRows)
private def box27688_11_gram44_run0 : Option (Grid 12) := box27688_11_gram44_run0Rows.map Grid.ofRows
private theorem box27688_11_gram44_run0_eq : (box27688_11_gram43_left.bind (run row27688Orientation.signs 9 0x52b6b573b2735273b39775a3327097407031)) = box27688_11_gram44_run0 := by decide +kernel

private theorem box27688_11_gram44_run : box27688_11_gram43_left.bind (run row27688Orientation.signs 9 0x52b6b573b2735273b39775a3327097407031) = box27688_11_gram44_run0 :=
  box27688_11_gram44_run0_eq

def box27688_11_gram44 : Tree 12 := .close 9 0x52b6b573b2735273b39775a3327097407031
private theorem box27688_11_gram44_checked : box27688_11_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram44_run (by decide +kernel)

private def box27688_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram43_right.bind (run row27688Orientation.signs 23 0x52b6b573b2735273b3715371b397b197b1a575a3b571537132709740a18775a3b193817391439043b37143717031))).map Grid.toRows)
private def box27688_11_gram45_run0 : Option (Grid 12) := box27688_11_gram45_run0Rows.map Grid.ofRows
private theorem box27688_11_gram45_run0_eq : (box27688_11_gram43_right.bind (run row27688Orientation.signs 23 0x52b6b573b2735273b3715371b397b197b1a575a3b571537132709740a18775a3b193817391439043b37143717031)) = box27688_11_gram45_run0 := by decide +kernel

private theorem box27688_11_gram45_run : box27688_11_gram43_right.bind (run row27688Orientation.signs 23 0x52b6b573b2735273b3715371b397b197b1a575a3b571537132709740a18775a3b193817391439043b37143717031) = box27688_11_gram45_run0 :=
  box27688_11_gram45_run0_eq

def box27688_11_gram45 : Tree 12 := .close 23 0x52b6b573b2735273b3715371b397b197b1a575a3b571537132709740a18775a3b193817391439043b37143717031
private theorem box27688_11_gram45_checked : box27688_11_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram45_run (by decide +kernel)

def box27688_11_gram43 : Tree 12 := .split 8 0xb3a9b1a5a973b5734031b1a7a3874371 1 7 (-87066100680975) box27688_11_gram44 box27688_11_gram45
private theorem box27688_11_gram43_checked : box27688_11_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram43_run box27688_11_gram43_left_eq box27688_11_gram43_right_eq box27688_11_gram44_checked box27688_11_gram45_checked

def box27688_11_gram39 : Tree 12 := .split 3 0x75a375a1a187 3 7 (34998720192659) box27688_11_gram40 box27688_11_gram43
private theorem box27688_11_gram39_checked : box27688_11_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram39_run box27688_11_gram39_left_eq box27688_11_gram39_right_eq box27688_11_gram40_checked box27688_11_gram43_checked

private def box27688_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram38_right.bind (run row27688Orientation.signs 8 0x43a775a1a471b0a7a187a087a1737031))).map Grid.toRows)
private def box27688_11_gram46_run0 : Option (Grid 12) := box27688_11_gram46_run0Rows.map Grid.ofRows
private theorem box27688_11_gram46_run0_eq : (box27688_11_gram38_right.bind (run row27688Orientation.signs 8 0x43a775a1a471b0a7a187a087a1737031)) = box27688_11_gram46_run0 := by decide +kernel

private theorem box27688_11_gram46_run : box27688_11_gram38_right.bind (run row27688Orientation.signs 8 0x43a775a1a471b0a7a187a087a1737031) = box27688_11_gram46_run0 :=
  box27688_11_gram46_run0_eq

private def box27688_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram46_run0 0 0 3 7 (34998720192659) false).map Grid.toRows)
private def box27688_11_gram46_left : Option (Grid 12) := box27688_11_gram46_leftRows.map Grid.ofRows
private theorem box27688_11_gram46_left_eq : splitChild? row27688Orientation.signs box27688_11_gram46_run0 0 0 3 7 (34998720192659) false = box27688_11_gram46_left := by decide +kernel

private def box27688_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram46_run0 0 0 3 7 (34998720192659) true).map Grid.toRows)
private def box27688_11_gram46_right : Option (Grid 12) := box27688_11_gram46_rightRows.map Grid.ofRows
private theorem box27688_11_gram46_right_eq : splitChild? row27688Orientation.signs box27688_11_gram46_run0 0 0 3 7 (34998720192659) true = box27688_11_gram46_right := by decide +kernel

private def box27688_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram46_left.bind (run row27688Orientation.signs 10 0xb1a5b571b173b371b1a5a1734031a387b5734371))).map Grid.toRows)
private def box27688_11_gram47_run0 : Option (Grid 12) := box27688_11_gram47_run0Rows.map Grid.ofRows
private theorem box27688_11_gram47_run0_eq : (box27688_11_gram46_left.bind (run row27688Orientation.signs 10 0xb1a5b571b173b371b1a5a1734031a387b5734371)) = box27688_11_gram47_run0 := by decide +kernel

private theorem box27688_11_gram47_run : box27688_11_gram46_left.bind (run row27688Orientation.signs 10 0xb1a5b571b173b371b1a5a1734031a387b5734371) = box27688_11_gram47_run0 :=
  box27688_11_gram47_run0_eq

private def box27688_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram47_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27688_11_gram47_left : Option (Grid 12) := box27688_11_gram47_leftRows.map Grid.ofRows
private theorem box27688_11_gram47_left_eq : splitChild? row27688Orientation.signs box27688_11_gram47_run0 0 0 1 7 (-75871531539907) false = box27688_11_gram47_left := by decide +kernel

private def box27688_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram47_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27688_11_gram47_right : Option (Grid 12) := box27688_11_gram47_rightRows.map Grid.ofRows
private theorem box27688_11_gram47_right_eq : splitChild? row27688Orientation.signs box27688_11_gram47_run0 0 0 1 7 (-75871531539907) true = box27688_11_gram47_right := by decide +kernel

private def box27688_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram47_left.bind (run row27688Orientation.signs 32 0xa175753275a1537152b6a175b2737532b571b37152b6b394b193b573b2735273b3715371b4909140b1a5b394b194b073904375a1b571b3714031b4903270a187b1a5a1738173b0739143904375a1b571b37143717031))).map Grid.toRows)
private def box27688_11_gram48_run0 : Option (Grid 12) := box27688_11_gram48_run0Rows.map Grid.ofRows
private theorem box27688_11_gram48_run0_eq : (box27688_11_gram47_left.bind (run row27688Orientation.signs 32 0xa175753275a1537152b6a175b2737532b571b37152b6b394b193b573b2735273b3715371b4909140b1a5b394b194b073904375a1b571b3714031b4903270a187b1a5a1738173b0739143904375a1b571b37143717031)) = box27688_11_gram48_run0 := by decide +kernel

private def box27688_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram48_run0.bind (run row27688Orientation.signs 11 0xa175753275a1537152b6a175b2737532b571b37152b6))).map Grid.toRows)
private def box27688_11_gram48_run32 : Option (Grid 12) := box27688_11_gram48_run32Rows.map Grid.ofRows
private theorem box27688_11_gram48_run32_eq : (box27688_11_gram48_run0.bind (run row27688Orientation.signs 11 0xa175753275a1537152b6a175b2737532b571b37152b6)) = box27688_11_gram48_run32 := by decide +kernel

private theorem box27688_11_gram48_run : box27688_11_gram47_left.bind (run row27688Orientation.signs 43 0xa175753275a1537152b6a175b2737532b571b37152b6b394b193b573b2735273b3715371b4909140b1a5b394b194b073904375a1b571b3714031b4903270a187b1a5a1738173b0739143904375a1b571b37143717031) = box27688_11_gram48_run32 :=
  run_from_eq row27688Orientation.signs 32 11 0xa175753275a1537152b6a175b2737532b571b37152b6b394b193b573b2735273b3715371b4909140b1a5b394b194b073904375a1b571b3714031b4903270a187b1a5a1738173b0739143904375a1b571b37143717031 box27688_11_gram48_run0_eq (box27688_11_gram48_run32_eq)

def box27688_11_gram48 : Tree 12 := .close 43 0xa175753275a1537152b6a175b2737532b571b37152b6b394b193b573b2735273b3715371b4909140b1a5b394b194b073904375a1b571b3714031b4903270a187b1a5a1738173b0739143904375a1b571b37143717031
private theorem box27688_11_gram48_checked : box27688_11_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram48_run (by decide +kernel)

private def box27688_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram47_right.bind (run row27688Orientation.signs 22 0xa15252b6b573b27352735371a287b3948273217375a1b49082703270a1878173b07380739043b37143717031))).map Grid.toRows)
private def box27688_11_gram49_run0 : Option (Grid 12) := box27688_11_gram49_run0Rows.map Grid.ofRows
private theorem box27688_11_gram49_run0_eq : (box27688_11_gram47_right.bind (run row27688Orientation.signs 22 0xa15252b6b573b27352735371a287b3948273217375a1b49082703270a1878173b07380739043b37143717031)) = box27688_11_gram49_run0 := by decide +kernel

private theorem box27688_11_gram49_run : box27688_11_gram47_right.bind (run row27688Orientation.signs 22 0xa15252b6b573b27352735371a287b3948273217375a1b49082703270a1878173b07380739043b37143717031) = box27688_11_gram49_run0 :=
  box27688_11_gram49_run0_eq

def box27688_11_gram49 : Tree 12 := .close 22 0xa15252b6b573b27352735371a287b3948273217375a1b49082703270a1878173b07380739043b37143717031
private theorem box27688_11_gram49_checked : box27688_11_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram49_run (by decide +kernel)

def box27688_11_gram47 : Tree 12 := .split 10 0xb1a5b571b173b371b1a5a1734031a387b5734371 1 7 (-75871531539907) box27688_11_gram48 box27688_11_gram49
private theorem box27688_11_gram47_checked : box27688_11_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram47_run box27688_11_gram47_left_eq box27688_11_gram47_right_eq box27688_11_gram48_checked box27688_11_gram49_checked

private def box27688_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram46_right.bind (run row27688Orientation.signs 14 0xb3a9b37575a3b5735371a94075a3a471a173a0734031a38743717031))).map Grid.toRows)
private def box27688_11_gram50_run0 : Option (Grid 12) := box27688_11_gram50_run0Rows.map Grid.ofRows
private theorem box27688_11_gram50_run0_eq : (box27688_11_gram46_right.bind (run row27688Orientation.signs 14 0xb3a9b37575a3b5735371a94075a3a471a173a0734031a38743717031)) = box27688_11_gram50_run0 := by decide +kernel

private theorem box27688_11_gram50_run : box27688_11_gram46_right.bind (run row27688Orientation.signs 14 0xb3a9b37575a3b5735371a94075a3a471a173a0734031a38743717031) = box27688_11_gram50_run0 :=
  box27688_11_gram50_run0_eq

private def box27688_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram50_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27688_11_gram50_left : Option (Grid 12) := box27688_11_gram50_leftRows.map Grid.ofRows
private theorem box27688_11_gram50_left_eq : splitChild? row27688Orientation.signs box27688_11_gram50_run0 0 0 1 7 (-75871531539907) false = box27688_11_gram50_left := by decide +kernel

private def box27688_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram50_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27688_11_gram50_right : Option (Grid 12) := box27688_11_gram50_rightRows.map Grid.ofRows
private theorem box27688_11_gram50_right_eq : splitChild? row27688Orientation.signs box27688_11_gram50_run0 0 0 1 7 (-75871531539907) true = box27688_11_gram50_right := by decide +kernel

private def box27688_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram50_left.bind (run row27688Orientation.signs 32 0xb1626152b27152b621a5b265b193b273b5629140b3a952b6b375b265b273a27352732173b57140313270a940b1a5b37575a3b193a173a07391439043a471537143717031))).map Grid.toRows)
private def box27688_11_gram51_run0 : Option (Grid 12) := box27688_11_gram51_run0Rows.map Grid.ofRows
private theorem box27688_11_gram51_run0_eq : (box27688_11_gram50_left.bind (run row27688Orientation.signs 32 0xb1626152b27152b621a5b265b193b273b5629140b3a952b6b375b265b273a27352732173b57140313270a940b1a5b37575a3b193a173a07391439043a471537143717031)) = box27688_11_gram51_run0 := by decide +kernel

private def box27688_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram51_run0.bind (run row27688Orientation.signs 2 0xb1626152))).map Grid.toRows)
private def box27688_11_gram51_run32 : Option (Grid 12) := box27688_11_gram51_run32Rows.map Grid.ofRows
private theorem box27688_11_gram51_run32_eq : (box27688_11_gram51_run0.bind (run row27688Orientation.signs 2 0xb1626152)) = box27688_11_gram51_run32 := by decide +kernel

private theorem box27688_11_gram51_run : box27688_11_gram50_left.bind (run row27688Orientation.signs 34 0xb1626152b27152b621a5b265b193b273b5629140b3a952b6b375b265b273a27352732173b57140313270a940b1a5b37575a3b193a173a07391439043a471537143717031) = box27688_11_gram51_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0xb1626152b27152b621a5b265b193b273b5629140b3a952b6b375b265b273a27352732173b57140313270a940b1a5b37575a3b193a173a07391439043a471537143717031 box27688_11_gram51_run0_eq (box27688_11_gram51_run32_eq)

def box27688_11_gram51 : Tree 12 := .close 34 0xb1626152b27152b621a5b265b193b273b5629140b3a952b6b375b265b273a27352732173b57140313270a940b1a5b37575a3b193a173a07391439043a471537143717031
private theorem box27688_11_gram51_checked : box27688_11_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram51_run (by decide +kernel)

private def box27688_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram50_right.bind (run row27688Orientation.signs 12 0x7152753252b6b273527321733270b37575a3b57353717031))).map Grid.toRows)
private def box27688_11_gram52_run0 : Option (Grid 12) := box27688_11_gram52_run0Rows.map Grid.ofRows
private theorem box27688_11_gram52_run0_eq : (box27688_11_gram50_right.bind (run row27688Orientation.signs 12 0x7152753252b6b273527321733270b37575a3b57353717031)) = box27688_11_gram52_run0 := by decide +kernel

private theorem box27688_11_gram52_run : box27688_11_gram50_right.bind (run row27688Orientation.signs 12 0x7152753252b6b273527321733270b37575a3b57353717031) = box27688_11_gram52_run0 :=
  box27688_11_gram52_run0_eq

def box27688_11_gram52 : Tree 12 := .close 12 0x7152753252b6b273527321733270b37575a3b57353717031
private theorem box27688_11_gram52_checked : box27688_11_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram52_run (by decide +kernel)

def box27688_11_gram50 : Tree 12 := .split 14 0xb3a9b37575a3b5735371a94075a3a471a173a0734031a38743717031 1 7 (-75871531539907) box27688_11_gram51 box27688_11_gram52
private theorem box27688_11_gram50_checked : box27688_11_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram50_run box27688_11_gram50_left_eq box27688_11_gram50_right_eq box27688_11_gram51_checked box27688_11_gram52_checked

def box27688_11_gram46 : Tree 12 := .split 8 0x43a775a1a471b0a7a187a087a1737031 3 7 (34998720192659) box27688_11_gram47 box27688_11_gram50
private theorem box27688_11_gram46_checked : box27688_11_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram46_run box27688_11_gram46_left_eq box27688_11_gram46_right_eq box27688_11_gram47_checked box27688_11_gram50_checked

def box27688_11_gram38 : Tree 12 := .split 1 0xa387 1 7 (-81468816110441) box27688_11_gram39 box27688_11_gram46
private theorem box27688_11_gram38_checked : box27688_11_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram38_run box27688_11_gram38_left_eq box27688_11_gram38_right_eq box27688_11_gram39_checked box27688_11_gram46_checked

private def box27688_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram37_right.bind (run row27688Orientation.signs 3 0xa387a0877031))).map Grid.toRows)
private def box27688_11_gram53_run0 : Option (Grid 12) := box27688_11_gram53_run0Rows.map Grid.ofRows
private theorem box27688_11_gram53_run0_eq : (box27688_11_gram37_right.bind (run row27688Orientation.signs 3 0xa387a0877031)) = box27688_11_gram53_run0 := by decide +kernel

private theorem box27688_11_gram53_run : box27688_11_gram37_right.bind (run row27688Orientation.signs 3 0xa387a0877031) = box27688_11_gram53_run0 :=
  box27688_11_gram53_run0_eq

private def box27688_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram53_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27688_11_gram53_left : Option (Grid 12) := box27688_11_gram53_leftRows.map Grid.ofRows
private theorem box27688_11_gram53_left_eq : splitChild? row27688Orientation.signs box27688_11_gram53_run0 0 0 1 7 (-81468816110441) false = box27688_11_gram53_left := by decide +kernel

private def box27688_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram53_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27688_11_gram53_right : Option (Grid 12) := box27688_11_gram53_rightRows.map Grid.ofRows
private theorem box27688_11_gram53_right_eq : splitChild? row27688Orientation.signs box27688_11_gram53_run0 0 0 1 7 (-81468816110441) true = box27688_11_gram53_right := by decide +kernel

private def box27688_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram53_left.bind (run row27688Orientation.signs 7 0x75a35371b3a575a3b573537175a3))).map Grid.toRows)
private def box27688_11_gram54_run0 : Option (Grid 12) := box27688_11_gram54_run0Rows.map Grid.ofRows
private theorem box27688_11_gram54_run0_eq : (box27688_11_gram53_left.bind (run row27688Orientation.signs 7 0x75a35371b3a575a3b573537175a3)) = box27688_11_gram54_run0 := by decide +kernel

private theorem box27688_11_gram54_run : box27688_11_gram53_left.bind (run row27688Orientation.signs 7 0x75a35371b3a575a3b573537175a3) = box27688_11_gram54_run0 :=
  box27688_11_gram54_run0_eq

private def box27688_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram54_run0 0 0 3 7 (54004219767781) false).map Grid.toRows)
private def box27688_11_gram54_left : Option (Grid 12) := box27688_11_gram54_leftRows.map Grid.ofRows
private theorem box27688_11_gram54_left_eq : splitChild? row27688Orientation.signs box27688_11_gram54_run0 0 0 3 7 (54004219767781) false = box27688_11_gram54_left := by decide +kernel

private def box27688_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram54_run0 0 0 3 7 (54004219767781) true).map Grid.toRows)
private def box27688_11_gram54_right : Option (Grid 12) := box27688_11_gram54_rightRows.map Grid.ofRows
private theorem box27688_11_gram54_right_eq : splitChild? row27688Orientation.signs box27688_11_gram54_run0 0 0 3 7 (54004219767781) true = box27688_11_gram54_right := by decide +kernel

private def box27688_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram54_left.bind (run row27688Orientation.signs 32 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5b26575a3b573b2735273b073b072b5626352967153717621a9b0b39752b6b3a5b26575a3b573b2735273b073b072b562615253719740914052b6b3a5b26575a39083b573b27352735371b3a952b6b3a598a375a3a973b573b273a273a1732173a0736372537140313270b3a9a387b37575a3a973b57380739143537143717031))).map Grid.toRows)
private def box27688_11_gram55_run0 : Option (Grid 12) := box27688_11_gram55_run0Rows.map Grid.ofRows
private theorem box27688_11_gram55_run0_eq : (box27688_11_gram54_left.bind (run row27688Orientation.signs 32 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5b26575a3b573b2735273b073b072b5626352967153717621a9b0b39752b6b3a5b26575a3b573b2735273b073b072b562615253719740914052b6b3a5b26575a39083b573b27352735371b3a952b6b3a598a375a3a973b573b273a273a1732173a0736372537140313270b3a9a387b37575a3a973b57380739143537143717031)) = box27688_11_gram55_run0 := by decide +kernel

private def box27688_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram55_run0.bind (run row27688Orientation.signs 32 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5b26575a3b573b2735273b073b072b5626352967153717621a9b0b39752b6b3a5b26575a3b573b2735273b073b072b562615253719740914052b6b3a5b26575a3))).map Grid.toRows)
private def box27688_11_gram55_run32 : Option (Grid 12) := box27688_11_gram55_run32Rows.map Grid.ofRows
private theorem box27688_11_gram55_run32_eq : (box27688_11_gram55_run0.bind (run row27688Orientation.signs 32 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5b26575a3b573b2735273b073b072b5626352967153717621a9b0b39752b6b3a5b26575a3b573b2735273b073b072b562615253719740914052b6b3a5b26575a3)) = box27688_11_gram55_run32 := by decide +kernel

private def box27688_11_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram55_run32.bind (run row27688Orientation.signs 32 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5))).map Grid.toRows)
private def box27688_11_gram55_run64 : Option (Grid 12) := box27688_11_gram55_run64Rows.map Grid.ofRows
private theorem box27688_11_gram55_run64_eq : (box27688_11_gram55_run32.bind (run row27688Orientation.signs 32 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5)) = box27688_11_gram55_run64 := by decide +kernel

private def box27688_11_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram55_run64.bind (run row27688Orientation.signs 1 0xb765))).map Grid.toRows)
private def box27688_11_gram55_run96 : Option (Grid 12) := box27688_11_gram55_run96Rows.map Grid.ofRows
private theorem box27688_11_gram55_run96_eq : (box27688_11_gram55_run64.bind (run row27688Orientation.signs 1 0xb765)) = box27688_11_gram55_run96 := by decide +kernel

private theorem box27688_11_gram55_run : box27688_11_gram54_left.bind (run row27688Orientation.signs 97 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5b26575a3b573b2735273b073b072b5626352967153717621a9b0b39752b6b3a5b26575a3b573b2735273b073b072b562615253719740914052b6b3a5b26575a39083b573b27352735371b3a952b6b3a598a375a3a973b573b273a273a1732173a0736372537140313270b3a9a387b37575a3a973b57380739143537143717031) = box27688_11_gram55_run96 :=
  run_from_eq row27688Orientation.signs 32 65 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5b26575a3b573b2735273b073b072b5626352967153717621a9b0b39752b6b3a5b26575a3b573b2735273b073b072b562615253719740914052b6b3a5b26575a39083b573b27352735371b3a952b6b3a598a375a3a973b573b273a273a1732173a0736372537140313270b3a9a387b37575a3a973b57380739143537143717031 box27688_11_gram55_run0_eq (run_from_eq row27688Orientation.signs 32 33 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5b26575a3b573b2735273b073b072b5626352967153717621a9b0b39752b6b3a5b26575a3b573b2735273b073b072b562615253719740914052b6b3a5b26575a3 box27688_11_gram55_run32_eq (run_from_eq row27688Orientation.signs 32 1 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5 box27688_11_gram55_run64_eq (box27688_11_gram55_run96_eq)))

def box27688_11_gram55 : Tree 12 := .close 97 0xb765b574b5627652763275325471b271b49063b9b3a932b752b6b1a521a5b375b265b17496a390a3b573b273b073a653b072b5627532a9b0b49063b9b3a952b6b3a5b26575a3b573b2735273b073b072b5626352967153717621a9b0b39752b6b3a5b26575a3b573b2735273b073b072b562615253719740914052b6b3a5b26575a39083b573b27352735371b3a952b6b3a598a375a3a973b573b273a273a1732173a0736372537140313270b3a9a387b37575a3a973b57380739143537143717031
private theorem box27688_11_gram55_checked : box27688_11_gram55.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram55_run (by decide +kernel)

private def box27688_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram54_right.bind (run row27688Orientation.signs 14 0x705252b6b5a375a352a3b273a2733270b3a7a387b3a5507353717031))).map Grid.toRows)
private def box27688_11_gram56_run0 : Option (Grid 12) := box27688_11_gram56_run0Rows.map Grid.ofRows
private theorem box27688_11_gram56_run0_eq : (box27688_11_gram54_right.bind (run row27688Orientation.signs 14 0x705252b6b5a375a352a3b273a2733270b3a7a387b3a5507353717031)) = box27688_11_gram56_run0 := by decide +kernel

private theorem box27688_11_gram56_run : box27688_11_gram54_right.bind (run row27688Orientation.signs 14 0x705252b6b5a375a352a3b273a2733270b3a7a387b3a5507353717031) = box27688_11_gram56_run0 :=
  box27688_11_gram56_run0_eq

def box27688_11_gram56 : Tree 12 := .close 14 0x705252b6b5a375a352a3b273a2733270b3a7a387b3a5507353717031
private theorem box27688_11_gram56_checked : box27688_11_gram56.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram56_run (by decide +kernel)

def box27688_11_gram54 : Tree 12 := .split 7 0x75a35371b3a575a3b573537175a3 3 7 (54004219767781) box27688_11_gram55 box27688_11_gram56
private theorem box27688_11_gram54_checked : box27688_11_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram54_run box27688_11_gram54_left_eq box27688_11_gram54_right_eq box27688_11_gram55_checked box27688_11_gram56_checked

private def box27688_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram53_right.bind (run row27688Orientation.signs 10 0xb3a975a3a940a4714031a1878173a07343717031))).map Grid.toRows)
private def box27688_11_gram57_run0 : Option (Grid 12) := box27688_11_gram57_run0Rows.map Grid.ofRows
private theorem box27688_11_gram57_run0_eq : (box27688_11_gram53_right.bind (run row27688Orientation.signs 10 0xb3a975a3a940a4714031a1878173a07343717031)) = box27688_11_gram57_run0 := by decide +kernel

private theorem box27688_11_gram57_run : box27688_11_gram53_right.bind (run row27688Orientation.signs 10 0xb3a975a3a940a4714031a1878173a07343717031) = box27688_11_gram57_run0 :=
  box27688_11_gram57_run0_eq

private def box27688_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram57_run0 0 0 3 7 (54004219767781) false).map Grid.toRows)
private def box27688_11_gram57_left : Option (Grid 12) := box27688_11_gram57_leftRows.map Grid.ofRows
private theorem box27688_11_gram57_left_eq : splitChild? row27688Orientation.signs box27688_11_gram57_run0 0 0 3 7 (54004219767781) false = box27688_11_gram57_left := by decide +kernel

private def box27688_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram57_run0 0 0 3 7 (54004219767781) true).map Grid.toRows)
private def box27688_11_gram57_right : Option (Grid 12) := box27688_11_gram57_rightRows.map Grid.ofRows
private theorem box27688_11_gram57_right_eq : splitChild? row27688Orientation.signs box27688_11_gram57_run0 0 0 3 7 (54004219767781) true = box27688_11_gram57_right := by decide +kernel

private def box27688_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram57_left.bind (run row27688Orientation.signs 20 0x32a7327575a3a25353a2a352537152b6b573b273a27352733270b3a9a387b37575a3b57353717031))).map Grid.toRows)
private def box27688_11_gram58_run0 : Option (Grid 12) := box27688_11_gram58_run0Rows.map Grid.ofRows
private theorem box27688_11_gram58_run0_eq : (box27688_11_gram57_left.bind (run row27688Orientation.signs 20 0x32a7327575a3a25353a2a352537152b6b573b273a27352733270b3a9a387b37575a3b57353717031)) = box27688_11_gram58_run0 := by decide +kernel

private theorem box27688_11_gram58_run : box27688_11_gram57_left.bind (run row27688Orientation.signs 20 0x32a7327575a3a25353a2a352537152b6b573b273a27352733270b3a9a387b37575a3b57353717031) = box27688_11_gram58_run0 :=
  box27688_11_gram58_run0_eq

def box27688_11_gram58 : Tree 12 := .close 20 0x32a7327575a3a25353a2a352537152b6b573b273a27352733270b3a9a387b37575a3b57353717031
private theorem box27688_11_gram58_checked : box27688_11_gram58.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram58_run (by decide +kernel)

private def box27688_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram57_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031))).map Grid.toRows)
private def box27688_11_gram59_run0 : Option (Grid 12) := box27688_11_gram59_run0Rows.map Grid.ofRows
private theorem box27688_11_gram59_run0_eq : (box27688_11_gram57_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031)) = box27688_11_gram59_run0 := by decide +kernel

private theorem box27688_11_gram59_run : box27688_11_gram57_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031) = box27688_11_gram59_run0 :=
  box27688_11_gram59_run0_eq

def box27688_11_gram59 : Tree 12 := .close 10 0x52b652a3b573b273a2733270b3a7a387b3757031
private theorem box27688_11_gram59_checked : box27688_11_gram59.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram59_run (by decide +kernel)

def box27688_11_gram57 : Tree 12 := .split 10 0xb3a975a3a940a4714031a1878173a07343717031 3 7 (54004219767781) box27688_11_gram58 box27688_11_gram59
private theorem box27688_11_gram57_checked : box27688_11_gram57.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram57_run box27688_11_gram57_left_eq box27688_11_gram57_right_eq box27688_11_gram58_checked box27688_11_gram59_checked

def box27688_11_gram53 : Tree 12 := .split 3 0xa387a0877031 1 7 (-81468816110441) box27688_11_gram54 box27688_11_gram57
private theorem box27688_11_gram53_checked : box27688_11_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram53_run box27688_11_gram53_left_eq box27688_11_gram53_right_eq box27688_11_gram54_checked box27688_11_gram57_checked

def box27688_11_gram37 : Tree 12 := .split 0 0x0 3 7 (44501469980220) box27688_11_gram38 box27688_11_gram53
private theorem box27688_11_gram37_checked : box27688_11_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram37_run box27688_11_gram37_left_eq box27688_11_gram37_right_eq box27688_11_gram38_checked box27688_11_gram53_checked

def box27688_11_gram19 : Tree 12 := .split 0 0x0 1 7 (-92663385251509) box27688_11_gram20 box27688_11_gram37
private theorem box27688_11_gram19_checked : box27688_11_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram19_run box27688_11_gram19_left_eq box27688_11_gram19_right_eq box27688_11_gram20_checked box27688_11_gram37_checked

private def box27688_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram18_right.bind (run row27688Orientation.signs 4 0xa387508480737031))).map Grid.toRows)
private def box27688_11_gram60_run0 : Option (Grid 12) := box27688_11_gram60_run0Rows.map Grid.ofRows
private theorem box27688_11_gram60_run0_eq : (box27688_11_gram18_right.bind (run row27688Orientation.signs 4 0xa387508480737031)) = box27688_11_gram60_run0 := by decide +kernel

private theorem box27688_11_gram60_run : box27688_11_gram18_right.bind (run row27688Orientation.signs 4 0xa387508480737031) = box27688_11_gram60_run0 :=
  box27688_11_gram60_run0_eq

private def box27688_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram60_run0 0 0 1 7 (-92663385251509) false).map Grid.toRows)
private def box27688_11_gram60_left : Option (Grid 12) := box27688_11_gram60_leftRows.map Grid.ofRows
private theorem box27688_11_gram60_left_eq : splitChild? row27688Orientation.signs box27688_11_gram60_run0 0 0 1 7 (-92663385251509) false = box27688_11_gram60_left := by decide +kernel

private def box27688_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram60_run0 0 0 1 7 (-92663385251509) true).map Grid.toRows)
private def box27688_11_gram60_right : Option (Grid 12) := box27688_11_gram60_rightRows.map Grid.ofRows
private theorem box27688_11_gram60_right_eq : splitChild? row27688Orientation.signs box27688_11_gram60_run0 0 0 1 7 (-92663385251509) true = box27688_11_gram60_right := by decide +kernel

private def box27688_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram60_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531))).map Grid.toRows)
private def box27688_11_gram61_run0 : Option (Grid 12) := box27688_11_gram61_run0Rows.map Grid.ofRows
private theorem box27688_11_gram61_run0_eq : (box27688_11_gram60_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531)) = box27688_11_gram61_run0 := by decide +kernel

private theorem box27688_11_gram61_run : box27688_11_gram60_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531) = box27688_11_gram61_run0 :=
  box27688_11_gram61_run0_eq

def box27688_11_gram61 : Tree 12 := .close 9 0x73a575a375212130321052a3217332717531
private theorem box27688_11_gram61_checked : box27688_11_gram61.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram61_run (by decide +kernel)

private def box27688_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram60_right.bind (run row27688Orientation.signs 32 0x735232b7b3a7a38752b6b265b7a3b2735273327052b6b3a57385b265b5a375a38573b2735273705170313270b3a7a387538752b6b3a5738575a3b5738573705170315031b3a7a38753877385758385735387738575a37541))).map Grid.toRows)
private def box27688_11_gram62_run0 : Option (Grid 12) := box27688_11_gram62_run0Rows.map Grid.ofRows
private theorem box27688_11_gram62_run0_eq : (box27688_11_gram60_right.bind (run row27688Orientation.signs 32 0x735232b7b3a7a38752b6b265b7a3b2735273327052b6b3a57385b265b5a375a38573b2735273705170313270b3a7a387538752b6b3a5738575a3b5738573705170315031b3a7a38753877385758385735387738575a37541)) = box27688_11_gram62_run0 := by decide +kernel

private def box27688_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram62_run0.bind (run row27688Orientation.signs 12 0x735232b7b3a7a38752b6b265b7a3b2735273327052b6b3a5))).map Grid.toRows)
private def box27688_11_gram62_run32 : Option (Grid 12) := box27688_11_gram62_run32Rows.map Grid.ofRows
private theorem box27688_11_gram62_run32_eq : (box27688_11_gram62_run0.bind (run row27688Orientation.signs 12 0x735232b7b3a7a38752b6b265b7a3b2735273327052b6b3a5)) = box27688_11_gram62_run32 := by decide +kernel

private theorem box27688_11_gram62_run : box27688_11_gram60_right.bind (run row27688Orientation.signs 44 0x735232b7b3a7a38752b6b265b7a3b2735273327052b6b3a57385b265b5a375a38573b2735273705170313270b3a7a387538752b6b3a5738575a3b5738573705170315031b3a7a38753877385758385735387738575a37541) = box27688_11_gram62_run32 :=
  run_from_eq row27688Orientation.signs 32 12 0x735232b7b3a7a38752b6b265b7a3b2735273327052b6b3a57385b265b5a375a38573b2735273705170313270b3a7a387538752b6b3a5738575a3b5738573705170315031b3a7a38753877385758385735387738575a37541 box27688_11_gram62_run0_eq (box27688_11_gram62_run32_eq)

def box27688_11_gram62 : Tree 12 := .close 44 0x735232b7b3a7a38752b6b265b7a3b2735273327052b6b3a57385b265b5a375a38573b2735273705170313270b3a7a387538752b6b3a5738575a3b5738573705170315031b3a7a38753877385758385735387738575a37541
private theorem box27688_11_gram62_checked : box27688_11_gram62.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram62_run (by decide +kernel)

def box27688_11_gram60 : Tree 12 := .split 4 0xa387508480737031 1 7 (-92663385251509) box27688_11_gram61 box27688_11_gram62
private theorem box27688_11_gram60_checked : box27688_11_gram60.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram60_run box27688_11_gram60_left_eq box27688_11_gram60_right_eq box27688_11_gram61_checked box27688_11_gram62_checked

def box27688_11_gram18 : Tree 12 := .split 0 0x0 3 7 (63506969555342) box27688_11_gram19 box27688_11_gram60
theorem box27688_11_gram18_checked : box27688_11_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram18_run box27688_11_gram18_left_eq box27688_11_gram18_right_eq box27688_11_gram19_checked box27688_11_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
