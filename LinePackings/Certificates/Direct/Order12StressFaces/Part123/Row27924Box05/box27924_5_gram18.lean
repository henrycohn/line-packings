module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.Bounds

/-! # Gram checks for row 27924 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram17_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27924_5_gram18_run0 : Option (Grid 12) := box27924_5_gram18_run0Rows.map Grid.ofRows
private theorem box27924_5_gram18_run0_eq : (box27924_5_gram17_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_5_gram18_run0 := by decide +kernel

private theorem box27924_5_gram18_run : box27924_5_gram17_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_5_gram18_run0 :=
  box27924_5_gram18_run0_eq

private def box27924_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram18_run0 0 0 3 7 (57792949212114) false).map Grid.toRows)
private def box27924_5_gram18_left : Option (Grid 12) := box27924_5_gram18_leftRows.map Grid.ofRows
private theorem box27924_5_gram18_left_eq : splitChild? row27924Orientation.signs box27924_5_gram18_run0 0 0 3 7 (57792949212114) false = box27924_5_gram18_left := by decide +kernel

private def box27924_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram18_run0 0 0 3 7 (57792949212114) true).map Grid.toRows)
private def box27924_5_gram18_right : Option (Grid 12) := box27924_5_gram18_rightRows.map Grid.ofRows
private theorem box27924_5_gram18_right_eq : splitChild? row27924Orientation.signs box27924_5_gram18_run0 0 0 3 7 (57792949212114) true = box27924_5_gram18_right := by decide +kernel

private def box27924_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram18_left.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_5_gram19_run0 : Option (Grid 12) := box27924_5_gram19_run0Rows.map Grid.ofRows
private theorem box27924_5_gram19_run0_eq : (box27924_5_gram18_left.bind (run row27924Orientation.signs 1 0x9783)) = box27924_5_gram19_run0 := by decide +kernel

private theorem box27924_5_gram19_run : box27924_5_gram18_left.bind (run row27924Orientation.signs 1 0x9783) = box27924_5_gram19_run0 :=
  box27924_5_gram19_run0_eq

private def box27924_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram19_run0 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27924_5_gram19_left : Option (Grid 12) := box27924_5_gram19_leftRows.map Grid.ofRows
private theorem box27924_5_gram19_left_eq : splitChild? row27924Orientation.signs box27924_5_gram19_run0 0 0 1 7 (-89116408366095) false = box27924_5_gram19_left := by decide +kernel

private def box27924_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram19_run0 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27924_5_gram19_right : Option (Grid 12) := box27924_5_gram19_rightRows.map Grid.ofRows
private theorem box27924_5_gram19_right_eq : splitChild? row27924Orientation.signs box27924_5_gram19_run0 0 0 1 7 (-89116408366095) true = box27924_5_gram19_right := by decide +kernel

private def box27924_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram19_left.bind (run row27924Orientation.signs 3 0x437554718271))).map Grid.toRows)
private def box27924_5_gram20_run0 : Option (Grid 12) := box27924_5_gram20_run0Rows.map Grid.ofRows
private theorem box27924_5_gram20_run0_eq : (box27924_5_gram19_left.bind (run row27924Orientation.signs 3 0x437554718271)) = box27924_5_gram20_run0 := by decide +kernel

private theorem box27924_5_gram20_run : box27924_5_gram19_left.bind (run row27924Orientation.signs 3 0x437554718271) = box27924_5_gram20_run0 :=
  box27924_5_gram20_run0_eq

private def box27924_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram20_run0 0 0 3 7 (38388251724900) false).map Grid.toRows)
private def box27924_5_gram20_left : Option (Grid 12) := box27924_5_gram20_leftRows.map Grid.ofRows
private theorem box27924_5_gram20_left_eq : splitChild? row27924Orientation.signs box27924_5_gram20_run0 0 0 3 7 (38388251724900) false = box27924_5_gram20_left := by decide +kernel

private def box27924_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram20_run0 0 0 3 7 (38388251724900) true).map Grid.toRows)
private def box27924_5_gram20_right : Option (Grid 12) := box27924_5_gram20_rightRows.map Grid.ofRows
private theorem box27924_5_gram20_right_eq : splitChild? row27924Orientation.signs box27924_5_gram20_run0 0 0 3 7 (38388251724900) true = box27924_5_gram20_right := by decide +kernel

private def box27924_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram20_left.bind (run row27924Orientation.signs 8 0x92309173327091b39783b173b7537031))).map Grid.toRows)
private def box27924_5_gram21_run0 : Option (Grid 12) := box27924_5_gram21_run0Rows.map Grid.ofRows
private theorem box27924_5_gram21_run0_eq : (box27924_5_gram20_left.bind (run row27924Orientation.signs 8 0x92309173327091b39783b173b7537031)) = box27924_5_gram21_run0 := by decide +kernel

private theorem box27924_5_gram21_run : box27924_5_gram20_left.bind (run row27924Orientation.signs 8 0x92309173327091b39783b173b7537031) = box27924_5_gram21_run0 :=
  box27924_5_gram21_run0_eq

private def box27924_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram21_run0 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27924_5_gram21_left : Option (Grid 12) := box27924_5_gram21_leftRows.map Grid.ofRows
private theorem box27924_5_gram21_left_eq : splitChild? row27924Orientation.signs box27924_5_gram21_run0 0 0 1 7 (-100805217387497) false = box27924_5_gram21_left := by decide +kernel

private def box27924_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram21_run0 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27924_5_gram21_right : Option (Grid 12) := box27924_5_gram21_rightRows.map Grid.ofRows
private theorem box27924_5_gram21_right_eq : splitChild? row27924Orientation.signs box27924_5_gram21_run0 0 0 1 7 (-100805217387497) true = box27924_5_gram21_right := by decide +kernel

private def box27924_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram21_left.bind (run row27924Orientation.signs 29 0x521021a9a2b6ba84b873b2739273b753ba43a3529781a281b451b397a2b6b175a574b27352732173b7535341504140313270a781547143717031))).map Grid.toRows)
private def box27924_5_gram22_run0 : Option (Grid 12) := box27924_5_gram22_run0Rows.map Grid.ofRows
private theorem box27924_5_gram22_run0_eq : (box27924_5_gram21_left.bind (run row27924Orientation.signs 29 0x521021a9a2b6ba84b873b2739273b753ba43a3529781a281b451b397a2b6b175a574b27352732173b7535341504140313270a781547143717031)) = box27924_5_gram22_run0 := by decide +kernel

private theorem box27924_5_gram22_run : box27924_5_gram21_left.bind (run row27924Orientation.signs 29 0x521021a9a2b6ba84b873b2739273b753ba43a3529781a281b451b397a2b6b175a574b27352732173b7535341504140313270a781547143717031) = box27924_5_gram22_run0 :=
  box27924_5_gram22_run0_eq

def box27924_5_gram22 : Tree 12 := .close 29 0x521021a9a2b6ba84b873b2739273b753ba43a3529781a281b451b397a2b6b175a574b27352732173b7535341504140313270a781547143717031
private theorem box27924_5_gram22_checked : box27924_5_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram22_run (by decide +kernel)

private def box27924_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram21_right.bind (run row27924Orientation.signs 26 0x521021a9a2b6ba84b873b273b753a291b451534150414031219092703270b397b4759273b1739173b75397815471537143717031))).map Grid.toRows)
private def box27924_5_gram23_run0 : Option (Grid 12) := box27924_5_gram23_run0Rows.map Grid.ofRows
private theorem box27924_5_gram23_run0_eq : (box27924_5_gram21_right.bind (run row27924Orientation.signs 26 0x521021a9a2b6ba84b873b273b753a291b451534150414031219092703270b397b4759273b1739173b75397815471537143717031)) = box27924_5_gram23_run0 := by decide +kernel

private theorem box27924_5_gram23_run : box27924_5_gram21_right.bind (run row27924Orientation.signs 26 0x521021a9a2b6ba84b873b273b753a291b451534150414031219092703270b397b4759273b1739173b75397815471537143717031) = box27924_5_gram23_run0 :=
  box27924_5_gram23_run0_eq

def box27924_5_gram23 : Tree 12 := .close 26 0x521021a9a2b6ba84b873b273b753a291b451534150414031219092703270b397b4759273b1739173b75397815471537143717031
private theorem box27924_5_gram23_checked : box27924_5_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram23_run (by decide +kernel)

def box27924_5_gram21 : Tree 12 := .split 8 0x92309173327091b39783b173b7537031 1 7 (-100805217387497) box27924_5_gram22 box27924_5_gram23
private theorem box27924_5_gram21_checked : box27924_5_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram21_run box27924_5_gram21_left_eq box27924_5_gram21_right_eq box27924_5_gram22_checked box27924_5_gram23_checked

private def box27924_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram20_right.bind (run row27924Orientation.signs 32 0xa2b6b475a174ba90a790a072a091a281a790a2b6a174a072a791a091a281ba90a2b6a174b273b073b753a791a091ba90b397a174b073b753a791a091b397a174b753a791a174a791b397a174b753a791b3972197a1749273a79192b7a174b273b753a791b397827391739073b7535341403132709175a184a08497838173807343717031))).map Grid.toRows)
private def box27924_5_gram24_run0 : Option (Grid 12) := box27924_5_gram24_run0Rows.map Grid.ofRows
private theorem box27924_5_gram24_run0_eq : (box27924_5_gram20_right.bind (run row27924Orientation.signs 32 0xa2b6b475a174ba90a790a072a091a281a790a2b6a174a072a791a091a281ba90a2b6a174b273b073b753a791a091ba90b397a174b073b753a791a091b397a174b753a791a174a791b397a174b753a791b3972197a1749273a79192b7a174b273b753a791b397827391739073b7535341403132709175a184a08497838173807343717031)) = box27924_5_gram24_run0 := by decide +kernel

private def box27924_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram24_run0.bind (run row27924Orientation.signs 32 0xa2b6b475a174ba90a790a072a091a281a790a2b6a174a072a791a091a281ba90a2b6a174b273b073b753a791a091ba90b397a174b073b753a791a091b397a174b753a791))).map Grid.toRows)
private def box27924_5_gram24_run32 : Option (Grid 12) := box27924_5_gram24_run32Rows.map Grid.ofRows
private theorem box27924_5_gram24_run32_eq : (box27924_5_gram24_run0.bind (run row27924Orientation.signs 32 0xa2b6b475a174ba90a790a072a091a281a790a2b6a174a072a791a091a281ba90a2b6a174b273b073b753a791a091ba90b397a174b073b753a791a091b397a174b753a791)) = box27924_5_gram24_run32 := by decide +kernel

private def box27924_5_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram24_run32.bind (run row27924Orientation.signs 2 0xa2b6b475))).map Grid.toRows)
private def box27924_5_gram24_run64 : Option (Grid 12) := box27924_5_gram24_run64Rows.map Grid.ofRows
private theorem box27924_5_gram24_run64_eq : (box27924_5_gram24_run32.bind (run row27924Orientation.signs 2 0xa2b6b475)) = box27924_5_gram24_run64 := by decide +kernel

private theorem box27924_5_gram24_run : box27924_5_gram20_right.bind (run row27924Orientation.signs 66 0xa2b6b475a174ba90a790a072a091a281a790a2b6a174a072a791a091a281ba90a2b6a174b273b073b753a791a091ba90b397a174b073b753a791a091b397a174b753a791a174a791b397a174b753a791b3972197a1749273a79192b7a174b273b753a791b397827391739073b7535341403132709175a184a08497838173807343717031) = box27924_5_gram24_run64 :=
  run_from_eq row27924Orientation.signs 32 34 0xa2b6b475a174ba90a790a072a091a281a790a2b6a174a072a791a091a281ba90a2b6a174b273b073b753a791a091ba90b397a174b073b753a791a091b397a174b753a791a174a791b397a174b753a791b3972197a1749273a79192b7a174b273b753a791b397827391739073b7535341403132709175a184a08497838173807343717031 box27924_5_gram24_run0_eq (run_from_eq row27924Orientation.signs 32 2 0xa2b6b475a174ba90a790a072a091a281a790a2b6a174a072a791a091a281ba90a2b6a174b273b073b753a791a091ba90b397a174b073b753a791a091b397a174b753a791 box27924_5_gram24_run32_eq (box27924_5_gram24_run64_eq))

private def box27924_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram24_run64 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27924_5_gram24_left : Option (Grid 12) := box27924_5_gram24_leftRows.map Grid.ofRows
private theorem box27924_5_gram24_left_eq : splitChild? row27924Orientation.signs box27924_5_gram24_run64 0 0 1 7 (-100805217387497) false = box27924_5_gram24_left := by decide +kernel

private def box27924_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram24_run64 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27924_5_gram24_right : Option (Grid 12) := box27924_5_gram24_rightRows.map Grid.ofRows
private theorem box27924_5_gram24_right_eq : splitChild? row27924Orientation.signs box27924_5_gram24_run64 0 0 1 7 (-100805217387497) true = box27924_5_gram24_right := by decide +kernel

private def box27924_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram24_left.bind (run row27924Orientation.signs 19 0x907292a1a2919271974194a0a1902190a174927391739073a072a781a2819471827132717031))).map Grid.toRows)
private def box27924_5_gram25_run0 : Option (Grid 12) := box27924_5_gram25_run0Rows.map Grid.ofRows
private theorem box27924_5_gram25_run0_eq : (box27924_5_gram24_left.bind (run row27924Orientation.signs 19 0x907292a1a2919271974194a0a1902190a174927391739073a072a781a2819471827132717031)) = box27924_5_gram25_run0 := by decide +kernel

private theorem box27924_5_gram25_run : box27924_5_gram24_left.bind (run row27924Orientation.signs 19 0x907292a1a2919271974194a0a1902190a174927391739073a072a781a2819471827132717031) = box27924_5_gram25_run0 :=
  box27924_5_gram25_run0_eq

def box27924_5_gram25 : Tree 12 := .close 19 0x907292a1a2919271974194a0a1902190a174927391739073a072a781a2819471827132717031
private theorem box27924_5_gram25_checked : box27924_5_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram25_run (by decide +kernel)

private def box27924_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram24_right.bind (run row27924Orientation.signs 19 0xa120a21021a92197a2b6ba84a174b8739173b453a072a791a091a781a2818471547143717031))).map Grid.toRows)
private def box27924_5_gram26_run0 : Option (Grid 12) := box27924_5_gram26_run0Rows.map Grid.ofRows
private theorem box27924_5_gram26_run0_eq : (box27924_5_gram24_right.bind (run row27924Orientation.signs 19 0xa120a21021a92197a2b6ba84a174b8739173b453a072a791a091a781a2818471547143717031)) = box27924_5_gram26_run0 := by decide +kernel

private theorem box27924_5_gram26_run : box27924_5_gram24_right.bind (run row27924Orientation.signs 19 0xa120a21021a92197a2b6ba84a174b8739173b453a072a791a091a781a2818471547143717031) = box27924_5_gram26_run0 :=
  box27924_5_gram26_run0_eq

def box27924_5_gram26 : Tree 12 := .close 19 0xa120a21021a92197a2b6ba84a174b8739173b453a072a791a091a781a2818471547143717031
private theorem box27924_5_gram26_checked : box27924_5_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram26_run (by decide +kernel)

def box27924_5_gram24 : Tree 12 := .split 66 0xa2b6b475a174ba90a790a072a091a281a790a2b6a174a072a791a091a281ba90a2b6a174b273b073b753a791a091ba90b397a174b073b753a791a091b397a174b753a791a174a791b397a174b753a791b3972197a1749273a79192b7a174b273b753a791b397827391739073b7535341403132709175a184a08497838173807343717031 1 7 (-100805217387497) box27924_5_gram25 box27924_5_gram26
private theorem box27924_5_gram24_checked : box27924_5_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box27924_5_gram24_run box27924_5_gram24_left_eq box27924_5_gram24_right_eq box27924_5_gram25_checked box27924_5_gram26_checked

def box27924_5_gram20 : Tree 12 := .split 3 0x437554718271 3 7 (38388251724900) box27924_5_gram21 box27924_5_gram24
private theorem box27924_5_gram20_checked : box27924_5_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram20_run box27924_5_gram20_left_eq box27924_5_gram20_right_eq box27924_5_gram21_checked box27924_5_gram24_checked

private def box27924_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram19_right.bind (run row27924Orientation.signs 14 0x978191739781917391b3b173b7535341a04140314371437554717031))).map Grid.toRows)
private def box27924_5_gram27_run0 : Option (Grid 12) := box27924_5_gram27_run0Rows.map Grid.ofRows
private theorem box27924_5_gram27_run0_eq : (box27924_5_gram19_right.bind (run row27924Orientation.signs 14 0x978191739781917391b3b173b7535341a04140314371437554717031)) = box27924_5_gram27_run0 := by decide +kernel

private theorem box27924_5_gram27_run : box27924_5_gram19_right.bind (run row27924Orientation.signs 14 0x978191739781917391b3b173b7535341a04140314371437554717031) = box27924_5_gram27_run0 :=
  box27924_5_gram27_run0_eq

private def box27924_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram27_run0 0 0 3 7 (38388251724900) false).map Grid.toRows)
private def box27924_5_gram27_left : Option (Grid 12) := box27924_5_gram27_leftRows.map Grid.ofRows
private theorem box27924_5_gram27_left_eq : splitChild? row27924Orientation.signs box27924_5_gram27_run0 0 0 3 7 (38388251724900) false = box27924_5_gram27_left := by decide +kernel

private def box27924_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram27_run0 0 0 3 7 (38388251724900) true).map Grid.toRows)
private def box27924_5_gram27_right : Option (Grid 12) := box27924_5_gram27_rightRows.map Grid.ofRows
private theorem box27924_5_gram27_right_eq : splitChild? row27924Orientation.signs box27924_5_gram27_run0 0 0 3 7 (38388251724900) true = box27924_5_gram27_right := by decide +kernel

private def box27924_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram27_left.bind (run row27924Orientation.signs 32 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0a190ba40b397b097a2b6b475ba84b873b27392739173b073b753a072b451b897b397a2b6b475ba84a793b873b273b173b753a352a791a291a0919781b4512190b897b397a2b6b475ba84a574b873b27392735273b1739173b753a7819781b451403132709230b397b475a18497839083b173917381738073b753437170313270))).map Grid.toRows)
private def box27924_5_gram28_run0 : Option (Grid 12) := box27924_5_gram28_run0Rows.map Grid.ofRows
private theorem box27924_5_gram28_run0_eq : (box27924_5_gram27_left.bind (run row27924Orientation.signs 32 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0a190ba40b397b097a2b6b475ba84b873b27392739173b073b753a072b451b897b397a2b6b475ba84a793b873b273b173b753a352a791a291a0919781b4512190b897b397a2b6b475ba84a574b873b27392735273b1739173b753a7819781b451403132709230b397b475a18497839083b173917381738073b753437170313270)) = box27924_5_gram28_run0 := by decide +kernel

private def box27924_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram28_run0.bind (run row27924Orientation.signs 32 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0a190ba40b397b097a2b6b475ba84b873b27392739173b073b753a072b451b897b397a2b6b475ba84a793b873b273b173b753a352a791a291a0919781b4512190))).map Grid.toRows)
private def box27924_5_gram28_run32 : Option (Grid 12) := box27924_5_gram28_run32Rows.map Grid.ofRows
private theorem box27924_5_gram28_run32_eq : (box27924_5_gram28_run0.bind (run row27924Orientation.signs 32 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0a190ba40b397b097a2b6b475ba84b873b27392739173b073b753a072b451b897b397a2b6b475ba84a793b873b273b173b753a352a791a291a0919781b4512190)) = box27924_5_gram28_run32 := by decide +kernel

private def box27924_5_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram28_run32.bind (run row27924Orientation.signs 18 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0))).map Grid.toRows)
private def box27924_5_gram28_run64 : Option (Grid 12) := box27924_5_gram28_run64Rows.map Grid.ofRows
private theorem box27924_5_gram28_run64_eq : (box27924_5_gram28_run32.bind (run row27924Orientation.signs 18 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0)) = box27924_5_gram28_run64 := by decide +kernel

private theorem box27924_5_gram28_run : box27924_5_gram27_left.bind (run row27924Orientation.signs 82 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0a190ba40b397b097a2b6b475ba84b873b27392739173b073b753a072b451b897b397a2b6b475ba84a793b873b273b173b753a352a791a291a0919781b4512190b897b397a2b6b475ba84a574b873b27392735273b1739173b753a7819781b451403132709230b397b475a18497839083b173917381738073b753437170313270) = box27924_5_gram28_run64 :=
  run_from_eq row27924Orientation.signs 32 50 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0a190ba40b397b097a2b6b475ba84b873b27392739173b073b753a072b451b897b397a2b6b475ba84a793b873b273b173b753a352a791a291a0919781b4512190b897b397a2b6b475ba84a574b873b27392735273b1739173b753a7819781b451403132709230b397b475a18497839083b173917381738073b753437170313270 box27924_5_gram28_run0_eq (run_from_eq row27924Orientation.signs 32 18 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0a190ba40b397b097a2b6b475ba84b873b27392739173b073b753a072b451b897b397a2b6b475ba84a793b873b273b173b753a352a791a291a0919781b4512190 box27924_5_gram28_run32_eq (box27924_5_gram28_run64_eq))

def box27924_5_gram28 : Tree 12 := .close 82 0xa741a190a720a2b690a4a174b2739173b753a072a791a291a09140919471a741974194a0a190ba40b397b097a2b6b475ba84b873b27392739173b073b753a072b451b897b397a2b6b475ba84a793b873b273b173b753a352a791a291a0919781b4512190b897b397a2b6b475ba84a574b873b27392735273b1739173b753a7819781b451403132709230b397b475a18497839083b173917381738073b753437170313270
private theorem box27924_5_gram28_checked : box27924_5_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram28_run (by decide +kernel)

private def box27924_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram27_right.bind (run row27924Orientation.signs 32 0x32b7b2a6ba53b753a352a29121309210321021a9b397a2b6a574a174a793b273ba53b753a352a281b397a2b6a574a174b273ba53b753a352a791b397a574a17492738273527391732173b753a79153413270b397a18497839283827391738173b7535371437170313270))).map Grid.toRows)
private def box27924_5_gram29_run0 : Option (Grid 12) := box27924_5_gram29_run0Rows.map Grid.ofRows
private theorem box27924_5_gram29_run0_eq : (box27924_5_gram27_right.bind (run row27924Orientation.signs 32 0x32b7b2a6ba53b753a352a29121309210321021a9b397a2b6a574a174a793b273ba53b753a352a281b397a2b6a574a174b273ba53b753a352a791b397a574a17492738273527391732173b753a79153413270b397a18497839283827391738173b7535371437170313270)) = box27924_5_gram29_run0 := by decide +kernel

private def box27924_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram29_run0.bind (run row27924Orientation.signs 21 0x32b7b2a6ba53b753a352a29121309210321021a9b397a2b6a574a174a793b273ba53b753a352a281b397))).map Grid.toRows)
private def box27924_5_gram29_run32 : Option (Grid 12) := box27924_5_gram29_run32Rows.map Grid.ofRows
private theorem box27924_5_gram29_run32_eq : (box27924_5_gram29_run0.bind (run row27924Orientation.signs 21 0x32b7b2a6ba53b753a352a29121309210321021a9b397a2b6a574a174a793b273ba53b753a352a281b397)) = box27924_5_gram29_run32 := by decide +kernel

private theorem box27924_5_gram29_run : box27924_5_gram27_right.bind (run row27924Orientation.signs 53 0x32b7b2a6ba53b753a352a29121309210321021a9b397a2b6a574a174a793b273ba53b753a352a281b397a2b6a574a174b273ba53b753a352a791b397a574a17492738273527391732173b753a79153413270b397a18497839283827391738173b7535371437170313270) = box27924_5_gram29_run32 :=
  run_from_eq row27924Orientation.signs 32 21 0x32b7b2a6ba53b753a352a29121309210321021a9b397a2b6a574a174a793b273ba53b753a352a281b397a2b6a574a174b273ba53b753a352a791b397a574a17492738273527391732173b753a79153413270b397a18497839283827391738173b7535371437170313270 box27924_5_gram29_run0_eq (box27924_5_gram29_run32_eq)

def box27924_5_gram29 : Tree 12 := .close 53 0x32b7b2a6ba53b753a352a29121309210321021a9b397a2b6a574a174a793b273ba53b753a352a281b397a2b6a574a174b273ba53b753a352a791b397a574a17492738273527391732173b753a79153413270b397a18497839283827391738173b7535371437170313270
private theorem box27924_5_gram29_checked : box27924_5_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram29_run (by decide +kernel)

def box27924_5_gram27 : Tree 12 := .split 14 0x978191739781917391b3b173b7535341a04140314371437554717031 3 7 (38388251724900) box27924_5_gram28 box27924_5_gram29
private theorem box27924_5_gram27_checked : box27924_5_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_5_gram27_run box27924_5_gram27_left_eq box27924_5_gram27_right_eq box27924_5_gram28_checked box27924_5_gram29_checked

def box27924_5_gram19 : Tree 12 := .split 1 0x9783 1 7 (-89116408366095) box27924_5_gram20 box27924_5_gram27
private theorem box27924_5_gram19_checked : box27924_5_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram19_run box27924_5_gram19_left_eq box27924_5_gram19_right_eq box27924_5_gram20_checked box27924_5_gram27_checked

private def box27924_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram18_right.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_5_gram30_run0 : Option (Grid 12) := box27924_5_gram30_run0Rows.map Grid.ofRows
private theorem box27924_5_gram30_run0_eq : (box27924_5_gram18_right.bind (run row27924Orientation.signs 1 0x9783)) = box27924_5_gram30_run0 := by decide +kernel

private theorem box27924_5_gram30_run : box27924_5_gram18_right.bind (run row27924Orientation.signs 1 0x9783) = box27924_5_gram30_run0 :=
  box27924_5_gram30_run0_eq

private def box27924_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram30_run0 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27924_5_gram30_left : Option (Grid 12) := box27924_5_gram30_leftRows.map Grid.ofRows
private theorem box27924_5_gram30_left_eq : splitChild? row27924Orientation.signs box27924_5_gram30_run0 0 0 1 7 (-89116408366095) false = box27924_5_gram30_left := by decide +kernel

private def box27924_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram30_run0 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27924_5_gram30_right : Option (Grid 12) := box27924_5_gram30_rightRows.map Grid.ofRows
private theorem box27924_5_gram30_right_eq : splitChild? row27924Orientation.signs box27924_5_gram30_run0 0 0 1 7 (-89116408366095) true = box27924_5_gram30_right := by decide +kernel

private def box27924_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram30_left.bind (run row27924Orientation.signs 10 0x3210928382735021213032109175217354713271))).map Grid.toRows)
private def box27924_5_gram31_run0 : Option (Grid 12) := box27924_5_gram31_run0Rows.map Grid.ofRows
private theorem box27924_5_gram31_run0_eq : (box27924_5_gram30_left.bind (run row27924Orientation.signs 10 0x3210928382735021213032109175217354713271)) = box27924_5_gram31_run0 := by decide +kernel

private theorem box27924_5_gram31_run : box27924_5_gram30_left.bind (run row27924Orientation.signs 10 0x3210928382735021213032109175217354713271) = box27924_5_gram31_run0 :=
  box27924_5_gram31_run0_eq

private def box27924_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram31_run0 0 0 3 7 (77197646699328) false).map Grid.toRows)
private def box27924_5_gram31_left : Option (Grid 12) := box27924_5_gram31_leftRows.map Grid.ofRows
private theorem box27924_5_gram31_left_eq : splitChild? row27924Orientation.signs box27924_5_gram31_run0 0 0 3 7 (77197646699328) false = box27924_5_gram31_left := by decide +kernel

private def box27924_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram31_run0 0 0 3 7 (77197646699328) true).map Grid.toRows)
private def box27924_5_gram31_right : Option (Grid 12) := box27924_5_gram31_rightRows.map Grid.ofRows
private theorem box27924_5_gram31_right_eq : splitChild? row27924Orientation.signs box27924_5_gram31_run0 0 0 3 7 (77197646699328) true = box27924_5_gram31_right := by decide +kernel

private def box27924_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram31_left.bind (run row27924Orientation.signs 7 0x9273917385414350a18497838173))).map Grid.toRows)
private def box27924_5_gram32_run0 : Option (Grid 12) := box27924_5_gram32_run0Rows.map Grid.ofRows
private theorem box27924_5_gram32_run0_eq : (box27924_5_gram31_left.bind (run row27924Orientation.signs 7 0x9273917385414350a18497838173)) = box27924_5_gram32_run0 := by decide +kernel

private theorem box27924_5_gram32_run : box27924_5_gram31_left.bind (run row27924Orientation.signs 7 0x9273917385414350a18497838173) = box27924_5_gram32_run0 :=
  box27924_5_gram32_run0_eq

private def box27924_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram32_run0 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27924_5_gram32_left : Option (Grid 12) := box27924_5_gram32_leftRows.map Grid.ofRows
private theorem box27924_5_gram32_left_eq : splitChild? row27924Orientation.signs box27924_5_gram32_run0 0 0 1 7 (-100805217387497) false = box27924_5_gram32_left := by decide +kernel

private def box27924_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram32_run0 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27924_5_gram32_right : Option (Grid 12) := box27924_5_gram32_rightRows.map Grid.ofRows
private theorem box27924_5_gram32_right_eq : splitChild? row27924Orientation.signs box27924_5_gram32_run0 0 0 1 7 (-100805217387497) true = box27924_5_gram32_right := by decide +kernel

private def box27924_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram32_left.bind (run row27924Orientation.signs 29 0xa2b6b273ba53b753a391a2815341ba9021303210b097a584a184a084a57482739173817321738073b753a7918571847154714371827132717031))).map Grid.toRows)
private def box27924_5_gram33_run0 : Option (Grid 12) := box27924_5_gram33_run0Rows.map Grid.ofRows
private theorem box27924_5_gram33_run0_eq : (box27924_5_gram32_left.bind (run row27924Orientation.signs 29 0xa2b6b273ba53b753a391a2815341ba9021303210b097a584a184a084a57482739173817321738073b753a7918571847154714371827132717031)) = box27924_5_gram33_run0 := by decide +kernel

private theorem box27924_5_gram33_run : box27924_5_gram32_left.bind (run row27924Orientation.signs 29 0xa2b6b273ba53b753a391a2815341ba9021303210b097a584a184a084a57482739173817321738073b753a7918571847154714371827132717031) = box27924_5_gram33_run0 :=
  box27924_5_gram33_run0_eq

def box27924_5_gram33 : Tree 12 := .close 29 0xa2b6b273ba53b753a391a2815341ba9021303210b097a584a184a084a57482739173817321738073b753a7918571847154714371827132717031
private theorem box27924_5_gram33_checked : box27924_5_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram33_run (by decide +kernel)

private def box27924_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram32_right.bind (run row27924Orientation.signs 30 0x21a9a2b692b6b2a6a184a174b2739273ba53b753a791a391a2818471534121903270a584a184a574917381739073a791857184715471437192717031))).map Grid.toRows)
private def box27924_5_gram34_run0 : Option (Grid 12) := box27924_5_gram34_run0Rows.map Grid.ofRows
private theorem box27924_5_gram34_run0_eq : (box27924_5_gram32_right.bind (run row27924Orientation.signs 30 0x21a9a2b692b6b2a6a184a174b2739273ba53b753a791a391a2818471534121903270a584a184a574917381739073a791857184715471437192717031)) = box27924_5_gram34_run0 := by decide +kernel

private theorem box27924_5_gram34_run : box27924_5_gram32_right.bind (run row27924Orientation.signs 30 0x21a9a2b692b6b2a6a184a174b2739273ba53b753a791a391a2818471534121903270a584a184a574917381739073a791857184715471437192717031) = box27924_5_gram34_run0 :=
  box27924_5_gram34_run0_eq

def box27924_5_gram34 : Tree 12 := .close 30 0x21a9a2b692b6b2a6a184a174b2739273ba53b753a791a391a2818471534121903270a584a184a574917381739073a791857184715471437192717031
private theorem box27924_5_gram34_checked : box27924_5_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram34_run (by decide +kernel)

def box27924_5_gram32 : Tree 12 := .split 7 0x9273917385414350a18497838173 1 7 (-100805217387497) box27924_5_gram33 box27924_5_gram34
private theorem box27924_5_gram32_checked : box27924_5_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram32_run box27924_5_gram32_left_eq box27924_5_gram32_right_eq box27924_5_gram33_checked box27924_5_gram34_checked

private def box27924_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram31_right.bind (run row27924Orientation.signs 32 0xba62a281b231ba212130321082b9329792b6b2a6b175a18481938273b253a1b291b2ba62b732b132a281b8215321ba902130321096ba92b6b2a6b175a184a0848193b253ba629152a28140315321ba904350213032105097b2a692738273b0739073b753b2537032a281a08153215021ba902130321095738273917321303210a08497832173b0738073b753437132717031))).map Grid.toRows)
private def box27924_5_gram35_run0 : Option (Grid 12) := box27924_5_gram35_run0Rows.map Grid.ofRows
private theorem box27924_5_gram35_run0_eq : (box27924_5_gram31_right.bind (run row27924Orientation.signs 32 0xba62a281b231ba212130321082b9329792b6b2a6b175a18481938273b253a1b291b2ba62b732b132a281b8215321ba902130321096ba92b6b2a6b175a184a0848193b253ba629152a28140315321ba904350213032105097b2a692738273b0739073b753b2537032a281a08153215021ba902130321095738273917321303210a08497832173b0738073b753437132717031)) = box27924_5_gram35_run0 := by decide +kernel

private def box27924_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram35_run0.bind (run row27924Orientation.signs 32 0xba62a281b231ba212130321082b9329792b6b2a6b175a18481938273b253a1b291b2ba62b732b132a281b8215321ba902130321096ba92b6b2a6b175a184a0848193b253ba629152a28140315321ba904350))).map Grid.toRows)
private def box27924_5_gram35_run32 : Option (Grid 12) := box27924_5_gram35_run32Rows.map Grid.ofRows
private theorem box27924_5_gram35_run32_eq : (box27924_5_gram35_run0.bind (run row27924Orientation.signs 32 0xba62a281b231ba212130321082b9329792b6b2a6b175a18481938273b253a1b291b2ba62b732b132a281b8215321ba902130321096ba92b6b2a6b175a184a0848193b253ba629152a28140315321ba904350)) = box27924_5_gram35_run32 := by decide +kernel

private def box27924_5_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram35_run32.bind (run row27924Orientation.signs 9 0xba62a281b231ba212130321082b9329792b6))).map Grid.toRows)
private def box27924_5_gram35_run64 : Option (Grid 12) := box27924_5_gram35_run64Rows.map Grid.ofRows
private theorem box27924_5_gram35_run64_eq : (box27924_5_gram35_run32.bind (run row27924Orientation.signs 9 0xba62a281b231ba212130321082b9329792b6)) = box27924_5_gram35_run64 := by decide +kernel

private theorem box27924_5_gram35_run : box27924_5_gram31_right.bind (run row27924Orientation.signs 73 0xba62a281b231ba212130321082b9329792b6b2a6b175a18481938273b253a1b291b2ba62b732b132a281b8215321ba902130321096ba92b6b2a6b175a184a0848193b253ba629152a28140315321ba904350213032105097b2a692738273b0739073b753b2537032a281a08153215021ba902130321095738273917321303210a08497832173b0738073b753437132717031) = box27924_5_gram35_run64 :=
  run_from_eq row27924Orientation.signs 32 41 0xba62a281b231ba212130321082b9329792b6b2a6b175a18481938273b253a1b291b2ba62b732b132a281b8215321ba902130321096ba92b6b2a6b175a184a0848193b253ba629152a28140315321ba904350213032105097b2a692738273b0739073b753b2537032a281a08153215021ba902130321095738273917321303210a08497832173b0738073b753437132717031 box27924_5_gram35_run0_eq (run_from_eq row27924Orientation.signs 32 9 0xba62a281b231ba212130321082b9329792b6b2a6b175a18481938273b253a1b291b2ba62b732b132a281b8215321ba902130321096ba92b6b2a6b175a184a0848193b253ba629152a28140315321ba904350 box27924_5_gram35_run32_eq (box27924_5_gram35_run64_eq))

def box27924_5_gram35 : Tree 12 := .close 73 0xba62a281b231ba212130321082b9329792b6b2a6b175a18481938273b253a1b291b2ba62b732b132a281b8215321ba902130321096ba92b6b2a6b175a184a0848193b253ba629152a28140315321ba904350213032105097b2a692738273b0739073b753b2537032a281a08153215021ba902130321095738273917321303210a08497832173b0738073b753437132717031
private theorem box27924_5_gram35_checked : box27924_5_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram35_run (by decide +kernel)

def box27924_5_gram31 : Tree 12 := .split 10 0x3210928382735021213032109175217354713271 3 7 (77197646699328) box27924_5_gram32 box27924_5_gram35
private theorem box27924_5_gram31_checked : box27924_5_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram31_run box27924_5_gram31_left_eq box27924_5_gram31_right_eq box27924_5_gram32_checked box27924_5_gram35_checked

private def box27924_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram30_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_5_gram36_run0 : Option (Grid 12) := box27924_5_gram36_run0Rows.map Grid.ofRows
private theorem box27924_5_gram36_run0_eq : (box27924_5_gram30_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_5_gram36_run0 := by decide +kernel

private theorem box27924_5_gram36_run : box27924_5_gram30_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_5_gram36_run0 :=
  box27924_5_gram36_run0_eq

private def box27924_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram36_run0 0 0 3 7 (77197646699328) false).map Grid.toRows)
private def box27924_5_gram36_left : Option (Grid 12) := box27924_5_gram36_leftRows.map Grid.ofRows
private theorem box27924_5_gram36_left_eq : splitChild? row27924Orientation.signs box27924_5_gram36_run0 0 0 3 7 (77197646699328) false = box27924_5_gram36_left := by decide +kernel

private def box27924_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram36_run0 0 0 3 7 (77197646699328) true).map Grid.toRows)
private def box27924_5_gram36_right : Option (Grid 12) := box27924_5_gram36_rightRows.map Grid.ofRows
private theorem box27924_5_gram36_right_eq : splitChild? row27924Orientation.signs box27924_5_gram36_run0 0 0 3 7 (77197646699328) true = box27924_5_gram36_right := by decide +kernel

private def box27924_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram36_left.bind (run row27924Orientation.signs 30 0xa791a2b6a574a174ba53a791a391a574a174b273b753a7915341a1749273827391732173a7914371327092874375a184978382739173817353717031))).map Grid.toRows)
private def box27924_5_gram37_run0 : Option (Grid 12) := box27924_5_gram37_run0Rows.map Grid.ofRows
private theorem box27924_5_gram37_run0_eq : (box27924_5_gram36_left.bind (run row27924Orientation.signs 30 0xa791a2b6a574a174ba53a791a391a574a174b273b753a7915341a1749273827391732173a7914371327092874375a184978382739173817353717031)) = box27924_5_gram37_run0 := by decide +kernel

private theorem box27924_5_gram37_run : box27924_5_gram36_left.bind (run row27924Orientation.signs 30 0xa791a2b6a574a174ba53a791a391a574a174b273b753a7915341a1749273827391732173a7914371327092874375a184978382739173817353717031) = box27924_5_gram37_run0 :=
  box27924_5_gram37_run0_eq

private def box27924_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram37_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27924_5_gram37_left : Option (Grid 12) := box27924_5_gram37_leftRows.map Grid.ofRows
private theorem box27924_5_gram37_left_eq : splitChild? row27924Orientation.signs box27924_5_gram37_run0 0 0 1 7 (-77427599344694) false = box27924_5_gram37_left := by decide +kernel

private def box27924_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram37_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27924_5_gram37_right : Option (Grid 12) := box27924_5_gram37_rightRows.map Grid.ofRows
private theorem box27924_5_gram37_right_eq : splitChild? row27924Orientation.signs box27924_5_gram37_run0 0 0 1 7 (-77427599344694) true = box27924_5_gram37_right := by decide +kernel

private def box27924_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram37_left.bind (run row27924Orientation.signs 23 0x92a1a29192712190921021a9a2b692b6b2a6a174b273917321739073ba53b753a352a791a281a371537182717031))).map Grid.toRows)
private def box27924_5_gram38_run0 : Option (Grid 12) := box27924_5_gram38_run0Rows.map Grid.ofRows
private theorem box27924_5_gram38_run0_eq : (box27924_5_gram37_left.bind (run row27924Orientation.signs 23 0x92a1a29192712190921021a9a2b692b6b2a6a174b273917321739073ba53b753a352a791a281a371537182717031)) = box27924_5_gram38_run0 := by decide +kernel

private theorem box27924_5_gram38_run : box27924_5_gram37_left.bind (run row27924Orientation.signs 23 0x92a1a29192712190921021a9a2b692b6b2a6a174b273917321739073ba53b753a352a791a281a371537182717031) = box27924_5_gram38_run0 :=
  box27924_5_gram38_run0_eq

def box27924_5_gram38 : Tree 12 := .close 23 0x92a1a29192712190921021a9a2b692b6b2a6a174b273917321739073ba53b753a352a791a281a371537182717031
private theorem box27924_5_gram38_checked : box27924_5_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram38_run (by decide +kernel)

private def box27924_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram37_right.bind (run row27924Orientation.signs 16 0x32b7b397b2a6ba53b753a253a352a39153413270a574a1749173547143717031))).map Grid.toRows)
private def box27924_5_gram39_run0 : Option (Grid 12) := box27924_5_gram39_run0Rows.map Grid.ofRows
private theorem box27924_5_gram39_run0_eq : (box27924_5_gram37_right.bind (run row27924Orientation.signs 16 0x32b7b397b2a6ba53b753a253a352a39153413270a574a1749173547143717031)) = box27924_5_gram39_run0 := by decide +kernel

private theorem box27924_5_gram39_run : box27924_5_gram37_right.bind (run row27924Orientation.signs 16 0x32b7b397b2a6ba53b753a253a352a39153413270a574a1749173547143717031) = box27924_5_gram39_run0 :=
  box27924_5_gram39_run0_eq

def box27924_5_gram39 : Tree 12 := .close 16 0x32b7b397b2a6ba53b753a253a352a39153413270a574a1749173547143717031
private theorem box27924_5_gram39_checked : box27924_5_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram39_run (by decide +kernel)

def box27924_5_gram37 : Tree 12 := .split 30 0xa791a2b6a574a174ba53a791a391a574a174b273b753a7915341a1749273827391732173a7914371327092874375a184978382739173817353717031 1 7 (-77427599344694) box27924_5_gram38 box27924_5_gram39
private theorem box27924_5_gram37_checked : box27924_5_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram37_run box27924_5_gram37_left_eq box27924_5_gram37_right_eq box27924_5_gram38_checked box27924_5_gram39_checked

private def box27924_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram36_right.bind (run row27924Orientation.signs 12 0x827332102180957382739173a18497838173807332717031))).map Grid.toRows)
private def box27924_5_gram40_run0 : Option (Grid 12) := box27924_5_gram40_run0Rows.map Grid.ofRows
private theorem box27924_5_gram40_run0_eq : (box27924_5_gram36_right.bind (run row27924Orientation.signs 12 0x827332102180957382739173a18497838173807332717031)) = box27924_5_gram40_run0 := by decide +kernel

private theorem box27924_5_gram40_run : box27924_5_gram36_right.bind (run row27924Orientation.signs 12 0x827332102180957382739173a18497838173807332717031) = box27924_5_gram40_run0 :=
  box27924_5_gram40_run0_eq

private def box27924_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram40_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27924_5_gram40_left : Option (Grid 12) := box27924_5_gram40_leftRows.map Grid.ofRows
private theorem box27924_5_gram40_left_eq : splitChild? row27924Orientation.signs box27924_5_gram40_run0 0 0 1 7 (-77427599344694) false = box27924_5_gram40_left := by decide +kernel

private def box27924_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram40_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27924_5_gram40_right : Option (Grid 12) := box27924_5_gram40_rightRows.map Grid.ofRows
private theorem box27924_5_gram40_right_eq : splitChild? row27924Orientation.signs box27924_5_gram40_run0 0 0 1 7 (-77427599344694) true = box27924_5_gram40_right := by decide +kernel

private def box27924_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram40_left.bind (run row27924Orientation.signs 32 0x32b7b2a6ba53b753ba62a352b732a281534121303210a2b6b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a184a57491738173a79184715471537132712180))).map Grid.toRows)
private def box27924_5_gram41_run0 : Option (Grid 12) := box27924_5_gram41_run0Rows.map Grid.ofRows
private theorem box27924_5_gram41_run0_eq : (box27924_5_gram40_left.bind (run row27924Orientation.signs 32 0x32b7b2a6ba53b753ba62a352b732a281534121303210a2b6b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a184a57491738173a79184715471537132712180)) = box27924_5_gram41_run0 := by decide +kernel

private def box27924_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram41_run0.bind (run row27924Orientation.signs 5 0x32b7b2a6ba53b753ba62))).map Grid.toRows)
private def box27924_5_gram41_run32 : Option (Grid 12) := box27924_5_gram41_run32Rows.map Grid.ofRows
private theorem box27924_5_gram41_run32_eq : (box27924_5_gram41_run0.bind (run row27924Orientation.signs 5 0x32b7b2a6ba53b753ba62)) = box27924_5_gram41_run32 := by decide +kernel

private theorem box27924_5_gram41_run : box27924_5_gram40_left.bind (run row27924Orientation.signs 37 0x32b7b2a6ba53b753ba62a352b732a281534121303210a2b6b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a184a57491738173a79184715471537132712180) = box27924_5_gram41_run32 :=
  run_from_eq row27924Orientation.signs 32 5 0x32b7b2a6ba53b753ba62a352b732a281534121303210a2b6b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a184a57491738173a79184715471537132712180 box27924_5_gram41_run0_eq (box27924_5_gram41_run32_eq)

def box27924_5_gram41 : Tree 12 := .close 37 0x32b7b2a6ba53b753ba62a352b732a281534121303210a2b6b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a184a57491738173a79184715471537132712180
private theorem box27924_5_gram41_checked : box27924_5_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram41_run (by decide +kernel)

private def box27924_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram40_right.bind (run row27924Orientation.signs 25 0x732121808210321021a8a2b6a1748273ba53b253a352a791a39121803270a184a574917381738073a791a281547153717031))).map Grid.toRows)
private def box27924_5_gram42_run0 : Option (Grid 12) := box27924_5_gram42_run0Rows.map Grid.ofRows
private theorem box27924_5_gram42_run0_eq : (box27924_5_gram40_right.bind (run row27924Orientation.signs 25 0x732121808210321021a8a2b6a1748273ba53b253a352a791a39121803270a184a574917381738073a791a281547153717031)) = box27924_5_gram42_run0 := by decide +kernel

private theorem box27924_5_gram42_run : box27924_5_gram40_right.bind (run row27924Orientation.signs 25 0x732121808210321021a8a2b6a1748273ba53b253a352a791a39121803270a184a574917381738073a791a281547153717031) = box27924_5_gram42_run0 :=
  box27924_5_gram42_run0_eq

def box27924_5_gram42 : Tree 12 := .close 25 0x732121808210321021a8a2b6a1748273ba53b253a352a791a39121803270a184a574917381738073a791a281547153717031
private theorem box27924_5_gram42_checked : box27924_5_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram42_run (by decide +kernel)

def box27924_5_gram40 : Tree 12 := .split 12 0x827332102180957382739173a18497838173807332717031 1 7 (-77427599344694) box27924_5_gram41 box27924_5_gram42
private theorem box27924_5_gram40_checked : box27924_5_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box27924_5_gram40_run box27924_5_gram40_left_eq box27924_5_gram40_right_eq box27924_5_gram41_checked box27924_5_gram42_checked

def box27924_5_gram36 : Tree 12 := .split 1 0x5471 3 7 (77197646699328) box27924_5_gram37 box27924_5_gram40
private theorem box27924_5_gram36_checked : box27924_5_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box27924_5_gram36_run box27924_5_gram36_left_eq box27924_5_gram36_right_eq box27924_5_gram37_checked box27924_5_gram40_checked

def box27924_5_gram30 : Tree 12 := .split 1 0x9783 1 7 (-89116408366095) box27924_5_gram31 box27924_5_gram36
private theorem box27924_5_gram30_checked : box27924_5_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_5_gram30_run box27924_5_gram30_left_eq box27924_5_gram30_right_eq box27924_5_gram31_checked box27924_5_gram36_checked

def box27924_5_gram18 : Tree 12 := .split 1 0x8271 3 7 (57792949212114) box27924_5_gram19 box27924_5_gram30
theorem box27924_5_gram18_checked : box27924_5_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram18_run box27924_5_gram18_left_eq box27924_5_gram18_right_eq box27924_5_gram19_checked box27924_5_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
