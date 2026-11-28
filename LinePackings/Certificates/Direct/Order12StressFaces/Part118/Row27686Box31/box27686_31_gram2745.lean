module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2729_right.bind (run row27686Orientation.signs 2 0xa4715471))).map Grid.toRows)
private def box27686_31_gram2745_run0 : Option (Grid 12) := box27686_31_gram2745_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2745_run0_eq : (box27686_31_gram2729_right.bind (run row27686Orientation.signs 2 0xa4715471)) = box27686_31_gram2745_run0 := by decide +kernel

private theorem box27686_31_gram2745_run : box27686_31_gram2729_right.bind (run row27686Orientation.signs 2 0xa4715471) = box27686_31_gram2745_run0 :=
  box27686_31_gram2745_run0_eq

private def box27686_31_gram2745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2745_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2745_left : Option (Grid 12) := box27686_31_gram2745_leftRows.map Grid.ofRows
private theorem box27686_31_gram2745_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2745_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2745_left := by decide +kernel

private def box27686_31_gram2745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2745_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2745_right : Option (Grid 12) := box27686_31_gram2745_rightRows.map Grid.ofRows
private theorem box27686_31_gram2745_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2745_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2745_right := by decide +kernel

private def box27686_31_gram2746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2745_left.bind (run row27686Orientation.signs 32 0xa27382737621213032109574b19381732173213032106175b794b38453719731423176212130321084a72173914387a12130321043a787a375a32173a37153717031))).map Grid.toRows)
private def box27686_31_gram2746_run0 : Option (Grid 12) := box27686_31_gram2746_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2746_run0_eq : (box27686_31_gram2745_left.bind (run row27686Orientation.signs 32 0xa27382737621213032109574b19381732173213032106175b794b38453719731423176212130321084a72173914387a12130321043a787a375a32173a37153717031)) = box27686_31_gram2746_run0 := by decide +kernel

private def box27686_31_gram2746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2746_run0.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_31_gram2746_run32 : Option (Grid 12) := box27686_31_gram2746_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2746_run32_eq : (box27686_31_gram2746_run0.bind (run row27686Orientation.signs 1 0xa273)) = box27686_31_gram2746_run32 := by decide +kernel

private theorem box27686_31_gram2746_run : box27686_31_gram2745_left.bind (run row27686Orientation.signs 33 0xa27382737621213032109574b19381732173213032106175b794b38453719731423176212130321084a72173914387a12130321043a787a375a32173a37153717031) = box27686_31_gram2746_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa27382737621213032109574b19381732173213032106175b794b38453719731423176212130321084a72173914387a12130321043a787a375a32173a37153717031 box27686_31_gram2746_run0_eq (box27686_31_gram2746_run32_eq)

private def box27686_31_gram2746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2746_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2746_left : Option (Grid 12) := box27686_31_gram2746_leftRows.map Grid.ofRows
private theorem box27686_31_gram2746_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2746_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2746_left := by decide +kernel

private def box27686_31_gram2746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2746_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2746_right : Option (Grid 12) := box27686_31_gram2746_rightRows.map Grid.ofRows
private theorem box27686_31_gram2746_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2746_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2746_right := by decide +kernel

private def box27686_31_gram2747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2746_left.bind (run row27686Orientation.signs 2 0x84a787a1))).map Grid.toRows)
private def box27686_31_gram2747_run0 : Option (Grid 12) := box27686_31_gram2747_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2747_run0_eq : (box27686_31_gram2746_left.bind (run row27686Orientation.signs 2 0x84a787a1)) = box27686_31_gram2747_run0 := by decide +kernel

private theorem box27686_31_gram2747_run : box27686_31_gram2746_left.bind (run row27686Orientation.signs 2 0x84a787a1) = box27686_31_gram2747_run0 :=
  box27686_31_gram2747_run0_eq

private def box27686_31_gram2747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2747_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2747_left : Option (Grid 12) := box27686_31_gram2747_leftRows.map Grid.ofRows
private theorem box27686_31_gram2747_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2747_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2747_left := by decide +kernel

private def box27686_31_gram2747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2747_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2747_right : Option (Grid 12) := box27686_31_gram2747_rightRows.map Grid.ofRows
private theorem box27686_31_gram2747_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2747_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2747_right := by decide +kernel

private def box27686_31_gram2748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2747_left.bind (run row27686Orientation.signs 28 0xb753b562b281b271b7617621b1766175b794b1938273527381732173b1629731762132106175b38487a32173914375a1b781a37153714371))).map Grid.toRows)
private def box27686_31_gram2748_run0 : Option (Grid 12) := box27686_31_gram2748_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2748_run0_eq : (box27686_31_gram2747_left.bind (run row27686Orientation.signs 28 0xb753b562b281b271b7617621b1766175b794b1938273527381732173b1629731762132106175b38487a32173914375a1b781a37153714371)) = box27686_31_gram2748_run0 := by decide +kernel

private theorem box27686_31_gram2748_run : box27686_31_gram2747_left.bind (run row27686Orientation.signs 28 0xb753b562b281b271b7617621b1766175b794b1938273527381732173b1629731762132106175b38487a32173914375a1b781a37153714371) = box27686_31_gram2748_run0 :=
  box27686_31_gram2748_run0_eq

def box27686_31_gram2748 : Tree 12 := .close 28 0xb753b562b281b271b7617621b1766175b794b1938273527381732173b1629731762132106175b38487a32173914375a1b781a37153714371
private theorem box27686_31_gram2748_checked : box27686_31_gram2748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2747_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2748_run (by decide +kernel)

private def box27686_31_gram2749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2747_right.bind (run row27686Orientation.signs 26 0xb76376537632b791b78163b9b376b17696756375b794b384b1849574b19397539543914375a184a1b781a4715471537143717621))).map Grid.toRows)
private def box27686_31_gram2749_run0 : Option (Grid 12) := box27686_31_gram2749_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2749_run0_eq : (box27686_31_gram2747_right.bind (run row27686Orientation.signs 26 0xb76376537632b791b78163b9b376b17696756375b794b384b1849574b19397539543914375a184a1b781a4715471537143717621)) = box27686_31_gram2749_run0 := by decide +kernel

private theorem box27686_31_gram2749_run : box27686_31_gram2747_right.bind (run row27686Orientation.signs 26 0xb76376537632b791b78163b9b376b17696756375b794b384b1849574b19397539543914375a184a1b781a4715471537143717621) = box27686_31_gram2749_run0 :=
  box27686_31_gram2749_run0_eq

def box27686_31_gram2749 : Tree 12 := .close 26 0xb76376537632b791b78163b9b376b17696756375b794b384b1849574b19397539543914375a184a1b781a4715471537143717621
private theorem box27686_31_gram2749_checked : box27686_31_gram2749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2747_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2749_run (by decide +kernel)

def box27686_31_gram2747 : Tree 12 := .split 2 0x84a787a1 1 7 (-35863253350089) box27686_31_gram2748 box27686_31_gram2749
private theorem box27686_31_gram2747_checked : box27686_31_gram2747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2746_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2747_run box27686_31_gram2747_left_eq box27686_31_gram2747_right_eq box27686_31_gram2748_checked box27686_31_gram2749_checked

private def box27686_31_gram2750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2746_right.bind (run row27686Orientation.signs 32 0xb265b593b2839543b562b281b341b490b17661a5b1756175b265b065b794b18475a390a3b493b193b083b5735273975391436052b781537153414031a621762143a761a56175b384a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2750_run0 : Option (Grid 12) := box27686_31_gram2750_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2750_run0_eq : (box27686_31_gram2746_right.bind (run row27686Orientation.signs 32 0xb265b593b2839543b562b281b341b490b17661a5b1756175b265b065b794b18475a390a3b493b193b083b5735273975391436052b781537153414031a621762143a761a56175b384a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621)) = box27686_31_gram2750_run0 := by decide +kernel

private def box27686_31_gram2750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2750_run0.bind (run row27686Orientation.signs 22 0xb265b593b2839543b562b281b341b490b17661a5b1756175b265b065b794b18475a390a3b493b193b083b573))).map Grid.toRows)
private def box27686_31_gram2750_run32 : Option (Grid 12) := box27686_31_gram2750_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2750_run32_eq : (box27686_31_gram2750_run0.bind (run row27686Orientation.signs 22 0xb265b593b2839543b562b281b341b490b17661a5b1756175b265b065b794b18475a390a3b493b193b083b573)) = box27686_31_gram2750_run32 := by decide +kernel

private theorem box27686_31_gram2750_run : box27686_31_gram2746_right.bind (run row27686Orientation.signs 54 0xb265b593b2839543b562b281b341b490b17661a5b1756175b265b065b794b18475a390a3b493b193b083b5735273975391436052b781537153414031a621762143a761a56175b384a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621) = box27686_31_gram2750_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb265b593b2839543b562b281b341b490b17661a5b1756175b265b065b794b18475a390a3b493b193b083b5735273975391436052b781537153414031a621762143a761a56175b384a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621 box27686_31_gram2750_run0_eq (box27686_31_gram2750_run32_eq)

def box27686_31_gram2750 : Tree 12 := .close 54 0xb265b593b2839543b562b281b341b490b17661a5b1756175b265b065b794b18475a390a3b493b193b083b5735273975391436052b781537153414031a621762143a761a56175b384a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621
private theorem box27686_31_gram2750_checked : box27686_31_gram2750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2746_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2750_run (by decide +kernel)

def box27686_31_gram2746 : Tree 12 := .split 33 0xa27382737621213032109574b19381732173213032106175b794b38453719731423176212130321084a72173914387a12130321043a787a375a32173a37153717031 1 10 (136869301531349) box27686_31_gram2747 box27686_31_gram2750
private theorem box27686_31_gram2746_checked : box27686_31_gram2746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2745_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2746_run box27686_31_gram2746_left_eq box27686_31_gram2746_right_eq box27686_31_gram2747_checked box27686_31_gram2750_checked

private def box27686_31_gram2751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2745_right.bind (run row27686Orientation.signs 14 0xa273827395414231762132102130321043a787a32173a072a3717031))).map Grid.toRows)
private def box27686_31_gram2751_run0 : Option (Grid 12) := box27686_31_gram2751_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2751_run0_eq : (box27686_31_gram2745_right.bind (run row27686Orientation.signs 14 0xa273827395414231762132102130321043a787a32173a072a3717031)) = box27686_31_gram2751_run0 := by decide +kernel

private theorem box27686_31_gram2751_run : box27686_31_gram2745_right.bind (run row27686Orientation.signs 14 0xa273827395414231762132102130321043a787a32173a072a3717031) = box27686_31_gram2751_run0 :=
  box27686_31_gram2751_run0_eq

private def box27686_31_gram2751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2751_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2751_left : Option (Grid 12) := box27686_31_gram2751_leftRows.map Grid.ofRows
private theorem box27686_31_gram2751_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2751_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2751_left := by decide +kernel

private def box27686_31_gram2751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2751_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2751_right : Option (Grid 12) := box27686_31_gram2751_rightRows.map Grid.ofRows
private theorem box27686_31_gram2751_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2751_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2751_right := by decide +kernel

private def box27686_31_gram2752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2751_left.bind (run row27686Orientation.signs 7 0xb193b38484a7617587a175a154a1))).map Grid.toRows)
private def box27686_31_gram2752_run0 : Option (Grid 12) := box27686_31_gram2752_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2752_run0_eq : (box27686_31_gram2751_left.bind (run row27686Orientation.signs 7 0xb193b38484a7617587a175a154a1)) = box27686_31_gram2752_run0 := by decide +kernel

private theorem box27686_31_gram2752_run : box27686_31_gram2751_left.bind (run row27686Orientation.signs 7 0xb193b38484a7617587a175a154a1) = box27686_31_gram2752_run0 :=
  box27686_31_gram2752_run0_eq

private def box27686_31_gram2752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2752_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2752_left : Option (Grid 12) := box27686_31_gram2752_leftRows.map Grid.ofRows
private theorem box27686_31_gram2752_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2752_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2752_left := by decide +kernel

private def box27686_31_gram2752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2752_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2752_right : Option (Grid 12) := box27686_31_gram2752_rightRows.map Grid.ofRows
private theorem box27686_31_gram2752_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2752_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2752_right := by decide +kernel

private def box27686_31_gram2753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2752_left.bind (run row27686Orientation.signs 32 0xb265b593b283b56282a1b281b371b17661a56175b794b1848273527381732173b7819731a6217621321084a76175957487a3b1938173217397539543914375a1a4715471a37153714371))).map Grid.toRows)
private def box27686_31_gram2753_run0 : Option (Grid 12) := box27686_31_gram2753_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2753_run0_eq : (box27686_31_gram2752_left.bind (run row27686Orientation.signs 32 0xb265b593b283b56282a1b281b371b17661a56175b794b1848273527381732173b7819731a6217621321084a76175957487a3b1938173217397539543914375a1a4715471a37153714371)) = box27686_31_gram2753_run0 := by decide +kernel

private def box27686_31_gram2753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2753_run0.bind (run row27686Orientation.signs 5 0xb265b593b283b56282a1))).map Grid.toRows)
private def box27686_31_gram2753_run32 : Option (Grid 12) := box27686_31_gram2753_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2753_run32_eq : (box27686_31_gram2753_run0.bind (run row27686Orientation.signs 5 0xb265b593b283b56282a1)) = box27686_31_gram2753_run32 := by decide +kernel

private theorem box27686_31_gram2753_run : box27686_31_gram2752_left.bind (run row27686Orientation.signs 37 0xb265b593b283b56282a1b281b371b17661a56175b794b1848273527381732173b7819731a6217621321084a76175957487a3b1938173217397539543914375a1a4715471a37153714371) = box27686_31_gram2753_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb265b593b283b56282a1b281b371b17661a56175b794b1848273527381732173b7819731a6217621321084a76175957487a3b1938173217397539543914375a1a4715471a37153714371 box27686_31_gram2753_run0_eq (box27686_31_gram2753_run32_eq)

def box27686_31_gram2753 : Tree 12 := .close 37 0xb265b593b283b56282a1b281b371b17661a56175b794b1848273527381732173b7819731a6217621321084a76175957487a3b1938173217397539543914375a1a4715471a37153714371
private theorem box27686_31_gram2753_checked : box27686_31_gram2753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2752_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2753_run (by decide +kernel)

private def box27686_31_gram2754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2752_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273954382a1b571b37153719541534132a043a7b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2754_run0 : Option (Grid 12) := box27686_31_gram2754_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2754_run0_eq : (box27686_31_gram2752_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273954382a1b571b37153719541534132a043a7b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621)) = box27686_31_gram2754_run0 := by decide +kernel

private def box27686_31_gram2754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2754_run0.bind (run row27686Orientation.signs 5 0xb265b593b28382735273))).map Grid.toRows)
private def box27686_31_gram2754_run32 : Option (Grid 12) := box27686_31_gram2754_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2754_run32_eq : (box27686_31_gram2754_run0.bind (run row27686Orientation.signs 5 0xb265b593b28382735273)) = box27686_31_gram2754_run32 := by decide +kernel

private theorem box27686_31_gram2754_run : box27686_31_gram2752_right.bind (run row27686Orientation.signs 37 0xb265b593b28382735273954382a1b571b37153719541534132a043a7b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621) = box27686_31_gram2754_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb265b593b28382735273954382a1b571b37153719541534132a043a7b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621 box27686_31_gram2754_run0_eq (box27686_31_gram2754_run32_eq)

def box27686_31_gram2754 : Tree 12 := .close 37 0xb265b593b28382735273954382a1b571b37153719541534132a043a7b1766175b794b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621
private theorem box27686_31_gram2754_checked : box27686_31_gram2754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2752_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2754_run (by decide +kernel)

def box27686_31_gram2752 : Tree 12 := .split 7 0xb193b38484a7617587a175a154a1 1 7 (-35863253350089) box27686_31_gram2753 box27686_31_gram2754
private theorem box27686_31_gram2752_checked : box27686_31_gram2752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2751_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2752_run box27686_31_gram2752_left_eq box27686_31_gram2752_right_eq box27686_31_gram2753_checked box27686_31_gram2754_checked

private def box27686_31_gram2755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2751_right.bind (run row27686Orientation.signs 32 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a2736052b78142315031a940b794b384957480a3b193527342732173507397539543914353715341a031403132a084a743a7b38487a384a287a175a154a182a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram2755_run0 : Option (Grid 12) := box27686_31_gram2755_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2755_run0_eq : (box27686_31_gram2751_right.bind (run row27686Orientation.signs 32 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a2736052b78142315031a940b794b384957480a3b193527342732173507397539543914353715341a031403132a084a743a7b38487a384a287a175a154a182a1a471a371a031)) = box27686_31_gram2755_run0 := by decide +kernel

private def box27686_31_gram2755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2755_run0.bind (run row27686Orientation.signs 16 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a2736052b781))).map Grid.toRows)
private def box27686_31_gram2755_run32 : Option (Grid 12) := box27686_31_gram2755_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2755_run32_eq : (box27686_31_gram2755_run0.bind (run row27686Orientation.signs 16 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a2736052b781)) = box27686_31_gram2755_run32 := by decide +kernel

private theorem box27686_31_gram2755_run : box27686_31_gram2751_right.bind (run row27686Orientation.signs 48 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a2736052b78142315031a940b794b384957480a3b193527342732173507397539543914353715341a031403132a084a743a7b38487a384a287a175a154a182a1a471a371a031) = box27686_31_gram2755_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a2736052b78142315031a940b794b384957480a3b193527342732173507397539543914353715341a031403132a084a743a7b38487a384a287a175a154a182a1a471a371a031 box27686_31_gram2755_run0_eq (box27686_31_gram2755_run32_eq)

def box27686_31_gram2755 : Tree 12 := .close 48 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a2736052b78142315031a940b794b384957480a3b193527342732173507397539543914353715341a031403132a084a743a7b38487a384a287a175a154a182a1a471a371a031
private theorem box27686_31_gram2755_checked : box27686_31_gram2755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2751_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2755_run (by decide +kernel)

def box27686_31_gram2751 : Tree 12 := .split 14 0xa273827395414231762132102130321043a787a32173a072a3717031 1 10 (136869301531349) box27686_31_gram2752 box27686_31_gram2755
private theorem box27686_31_gram2751_checked : box27686_31_gram2751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2745_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2751_run box27686_31_gram2751_left_eq box27686_31_gram2751_right_eq box27686_31_gram2752_checked box27686_31_gram2755_checked

def box27686_31_gram2745 : Tree 12 := .split 2 0xa4715471 3 7 (39811208868844) box27686_31_gram2746 box27686_31_gram2751
theorem box27686_31_gram2745_checked : box27686_31_gram2745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2729_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2745_run box27686_31_gram2745_left_eq box27686_31_gram2745_right_eq box27686_31_gram2746_checked box27686_31_gram2751_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
