module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1760_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031))).map Grid.toRows)
private def box27686_29_gram1761_run0 : Option (Grid 12) := box27686_29_gram1761_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1761_run0_eq : (box27686_29_gram1760_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031)) = box27686_29_gram1761_run0 := by decide +kernel

private theorem box27686_29_gram1761_run : box27686_29_gram1760_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031) = box27686_29_gram1761_run0 :=
  box27686_29_gram1761_run0_eq

private def box27686_29_gram1761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1761_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1761_left : Option (Grid 12) := box27686_29_gram1761_leftRows.map Grid.ofRows
private theorem box27686_29_gram1761_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1761_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1761_left := by decide +kernel

private def box27686_29_gram1761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1761_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1761_right : Option (Grid 12) := box27686_29_gram1761_rightRows.map Grid.ofRows
private theorem box27686_29_gram1761_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1761_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1761_right := by decide +kernel

private def box27686_29_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1761_left.bind (run row27686Orientation.signs 14 0x9783984084a08490983084a7807387a1847187a3a073a471a371a051))).map Grid.toRows)
private def box27686_29_gram1762_run0 : Option (Grid 12) := box27686_29_gram1762_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1762_run0_eq : (box27686_29_gram1761_left.bind (run row27686Orientation.signs 14 0x9783984084a08490983084a7807387a1847187a3a073a471a371a051)) = box27686_29_gram1762_run0 := by decide +kernel

private theorem box27686_29_gram1762_run : box27686_29_gram1761_left.bind (run row27686Orientation.signs 14 0x9783984084a08490983084a7807387a1847187a3a073a471a371a051) = box27686_29_gram1762_run0 :=
  box27686_29_gram1762_run0_eq

private def box27686_29_gram1762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1762_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram1762_left : Option (Grid 12) := box27686_29_gram1762_leftRows.map Grid.ofRows
private theorem box27686_29_gram1762_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1762_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram1762_left := by decide +kernel

private def box27686_29_gram1762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1762_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram1762_right : Option (Grid 12) := box27686_29_gram1762_rightRows.map Grid.ofRows
private theorem box27686_29_gram1762_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1762_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram1762_right := by decide +kernel

private def box27686_29_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1762_left.bind (run row27686Orientation.signs 32 0x91879174879397839873817387a19731917481939783917387a19174819397839173984387a1847184a091748493819397839173a0738073914387a143717031))).map Grid.toRows)
private def box27686_29_gram1763_run0 : Option (Grid 12) := box27686_29_gram1763_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1763_run0_eq : (box27686_29_gram1762_left.bind (run row27686Orientation.signs 32 0x91879174879397839873817387a19731917481939783917387a19174819397839173984387a1847184a091748493819397839173a0738073914387a143717031)) = box27686_29_gram1763_run0 := by decide +kernel

private theorem box27686_29_gram1763_run : box27686_29_gram1762_left.bind (run row27686Orientation.signs 32 0x91879174879397839873817387a19731917481939783917387a19174819397839173984387a1847184a091748493819397839173a0738073914387a143717031) = box27686_29_gram1763_run0 :=
  box27686_29_gram1763_run0_eq

def box27686_29_gram1763 : Tree 12 := .close 32 0x91879174879397839873817387a19731917481939783917387a19174819397839173984387a1847184a091748493819397839173a0738073914387a143717031
private theorem box27686_29_gram1763_checked : box27686_29_gram1763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1762_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1763_run (by decide +kernel)

private def box27686_29_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1762_right.bind (run row27686Orientation.signs 32 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a9749174819397839173807387a190319840917481939783b1839173807387a1b3989174b79381939783917387a19840b398917481939783807387a184a1917481939783917387a197319840917481939783917387a19174849381939783a27352732173984387a184a1403184a03270984084a78193a073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1764_run0 : Option (Grid 12) := box27686_29_gram1764_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1764_run0_eq : (box27686_29_gram1762_right.bind (run row27686Orientation.signs 32 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a9749174819397839173807387a190319840917481939783b1839173807387a1b3989174b79381939783917387a19840b398917481939783807387a184a1917481939783917387a197319840917481939783917387a19174849381939783a27352732173984387a184a1403184a03270984084a78193a073914387a175a1a471a37143717031)) = box27686_29_gram1764_run0 := by decide +kernel

private def box27686_29_gram1764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1764_run0.bind (run row27686Orientation.signs 32 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a9749174819397839173807387a190319840917481939783b1839173807387a1b3989174b79381939783917387a19840b398917481939783807387a184a19174819397839173))).map Grid.toRows)
private def box27686_29_gram1764_run32 : Option (Grid 12) := box27686_29_gram1764_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1764_run32_eq : (box27686_29_gram1764_run0.bind (run row27686Orientation.signs 32 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a9749174819397839173807387a190319840917481939783b1839173807387a1b3989174b79381939783917387a19840b398917481939783807387a184a19174819397839173)) = box27686_29_gram1764_run32 := by decide +kernel

private def box27686_29_gram1764_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1764_run32.bind (run row27686Orientation.signs 32 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a97491748193))).map Grid.toRows)
private def box27686_29_gram1764_run64 : Option (Grid 12) := box27686_29_gram1764_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1764_run64_eq : (box27686_29_gram1764_run32.bind (run row27686Orientation.signs 32 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a97491748193)) = box27686_29_gram1764_run64 := by decide +kernel

private def box27686_29_gram1764_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1764_run64.bind (run row27686Orientation.signs 3 0x7152753252b6))).map Grid.toRows)
private def box27686_29_gram1764_run96 : Option (Grid 12) := box27686_29_gram1764_run96Rows.map Grid.ofRows
private theorem box27686_29_gram1764_run96_eq : (box27686_29_gram1764_run64.bind (run row27686Orientation.signs 3 0x7152753252b6)) = box27686_29_gram1764_run96 := by decide +kernel

private theorem box27686_29_gram1764_run : box27686_29_gram1762_right.bind (run row27686Orientation.signs 99 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a9749174819397839173807387a190319840917481939783b1839173807387a1b3989174b79381939783917387a19840b398917481939783807387a184a1917481939783917387a197319840917481939783917387a19174849381939783a27352732173984387a184a1403184a03270984084a78193a073914387a175a1a471a37143717031) = box27686_29_gram1764_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a9749174819397839173807387a190319840917481939783b1839173807387a1b3989174b79381939783917387a19840b398917481939783807387a184a1917481939783917387a197319840917481939783917387a19174849381939783a27352732173984387a184a1403184a03270984084a78193a073914387a175a1a471a37143717031 box27686_29_gram1764_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a9749174819397839173807387a190319840917481939783b1839173807387a1b3989174b79381939783917387a19840b398917481939783807387a184a19174819397839173 box27686_29_gram1764_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a97491748193 box27686_29_gram1764_run64_eq (box27686_29_gram1764_run96_eq)))

def box27686_29_gram1764 : Tree 12 := .close 99 0x7152753252b6b281b198b597b297b184819382739173b7819731873192a08490a9809840b198b1849174819397839173807387a1a08195718471903180318490a9749174819397839173807387a190319840917481939783b1839173807387a1b3989174b79381939783917387a19840b398917481939783807387a184a1917481939783917387a197319840917481939783917387a19174849381939783a27352732173984387a184a1403184a03270984084a78193a073914387a175a1a471a37143717031
private theorem box27686_29_gram1764_checked : box27686_29_gram1764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1762_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1764_run (by decide +kernel)

def box27686_29_gram1762 : Tree 12 := .split 14 0x9783984084a08490983084a7807387a1847187a3a073a471a371a051 1 7 (-62419363790849) box27686_29_gram1763 box27686_29_gram1764
private theorem box27686_29_gram1762_checked : box27686_29_gram1762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1761_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1762_run box27686_29_gram1762_left_eq box27686_29_gram1762_right_eq box27686_29_gram1763_checked box27686_29_gram1764_checked

private def box27686_29_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1761_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_29_gram1765_run0 : Option (Grid 12) := box27686_29_gram1765_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1765_run0_eq : (box27686_29_gram1761_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_29_gram1765_run0 := by decide +kernel

private theorem box27686_29_gram1765_run : box27686_29_gram1761_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_29_gram1765_run0 :=
  box27686_29_gram1765_run0_eq

private def box27686_29_gram1765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1765_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram1765_left : Option (Grid 12) := box27686_29_gram1765_leftRows.map Grid.ofRows
private theorem box27686_29_gram1765_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1765_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram1765_left := by decide +kernel

private def box27686_29_gram1765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1765_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram1765_right : Option (Grid 12) := box27686_29_gram1765_rightRows.map Grid.ofRows
private theorem box27686_29_gram1765_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1765_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram1765_right := by decide +kernel

private def box27686_29_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1765_left.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b5978193987382739173b781957187419731b198b1849174b7939783b18387a184909840b3988193917380738471903198409174978387a1819391738471984091749783807387a18193984384a09840849352732173807340313270984084a787a380a3a073914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_29_gram1766_run0 : Option (Grid 12) := box27686_29_gram1766_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1766_run0_eq : (box27686_29_gram1765_left.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b5978193987382739173b781957187419731b198b1849174b7939783b18387a184909840b3988193917380738471903198409174978387a1819391738471984091749783807387a18193984384a09840849352732173807340313270984084a787a380a3a073914375a1a4718471a37143717031)) = box27686_29_gram1766_run0 := by decide +kernel

private def box27686_29_gram1766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1766_run0.bind (run row27686Orientation.signs 31 0x52b6b28182718731b198b5978193987382739173b781957187419731b198b1849174b7939783b18387a184909840b3988193917380738471903198409174))).map Grid.toRows)
private def box27686_29_gram1766_run32 : Option (Grid 12) := box27686_29_gram1766_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1766_run32_eq : (box27686_29_gram1766_run0.bind (run row27686Orientation.signs 31 0x52b6b28182718731b198b5978193987382739173b781957187419731b198b1849174b7939783b18387a184909840b3988193917380738471903198409174)) = box27686_29_gram1766_run32 := by decide +kernel

private theorem box27686_29_gram1766_run : box27686_29_gram1765_left.bind (run row27686Orientation.signs 63 0x52b6b28182718731b198b5978193987382739173b781957187419731b198b1849174b7939783b18387a184909840b3988193917380738471903198409174978387a1819391738471984091749783807387a18193984384a09840849352732173807340313270984084a787a380a3a073914375a1a4718471a37143717031) = box27686_29_gram1766_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x52b6b28182718731b198b5978193987382739173b781957187419731b198b1849174b7939783b18387a184909840b3988193917380738471903198409174978387a1819391738471984091749783807387a18193984384a09840849352732173807340313270984084a787a380a3a073914375a1a4718471a37143717031 box27686_29_gram1766_run0_eq (box27686_29_gram1766_run32_eq)

def box27686_29_gram1766 : Tree 12 := .close 63 0x52b6b28182718731b198b5978193987382739173b781957187419731b198b1849174b7939783b18387a184909840b3988193917380738471903198409174978387a1819391738471984091749783807387a18193984384a09840849352732173807340313270984084a787a380a3a073914375a1a4718471a37143717031
private theorem box27686_29_gram1766_checked : box27686_29_gram1766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1765_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1766_run (by decide +kernel)

private def box27686_29_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1765_right.bind (run row27686Orientation.signs 22 0x9840807387a184a081939840849380734031984084a787a380a3a0739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1767_run0 : Option (Grid 12) := box27686_29_gram1767_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1767_run0_eq : (box27686_29_gram1765_right.bind (run row27686Orientation.signs 22 0x9840807387a184a081939840849380734031984084a787a380a3a0739143a07287a175a1a471a37143717031)) = box27686_29_gram1767_run0 := by decide +kernel

private theorem box27686_29_gram1767_run : box27686_29_gram1765_right.bind (run row27686Orientation.signs 22 0x9840807387a184a081939840849380734031984084a787a380a3a0739143a07287a175a1a471a37143717031) = box27686_29_gram1767_run0 :=
  box27686_29_gram1767_run0_eq

private def box27686_29_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1767_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram1767_left : Option (Grid 12) := box27686_29_gram1767_leftRows.map Grid.ofRows
private theorem box27686_29_gram1767_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1767_run0 0 0 3 7 (74241901894555) false = box27686_29_gram1767_left := by decide +kernel

private def box27686_29_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1767_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram1767_right : Option (Grid 12) := box27686_29_gram1767_rightRows.map Grid.ofRows
private theorem box27686_29_gram1767_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1767_run0 0 0 3 7 (74241901894555) true = box27686_29_gram1767_right := by decide +kernel

private def box27686_29_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1767_left.bind (run row27686Orientation.signs 9 0x217332708193914363725371437170313270))).map Grid.toRows)
private def box27686_29_gram1768_run0 : Option (Grid 12) := box27686_29_gram1768_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1768_run0_eq : (box27686_29_gram1767_left.bind (run row27686Orientation.signs 9 0x217332708193914363725371437170313270)) = box27686_29_gram1768_run0 := by decide +kernel

private theorem box27686_29_gram1768_run : box27686_29_gram1767_left.bind (run row27686Orientation.signs 9 0x217332708193914363725371437170313270) = box27686_29_gram1768_run0 :=
  box27686_29_gram1768_run0_eq

private def box27686_29_gram1768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1768_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1768_left : Option (Grid 12) := box27686_29_gram1768_leftRows.map Grid.ofRows
private theorem box27686_29_gram1768_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1768_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1768_left := by decide +kernel

private def box27686_29_gram1768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1768_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1768_right : Option (Grid 12) := box27686_29_gram1768_rightRows.map Grid.ofRows
private theorem box27686_29_gram1768_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1768_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1768_right := by decide +kernel

private def box27686_29_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1768_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a1967186217621984061a5849381939173a65376536352537197319031403198409174978382735273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_29_gram1769_run0 : Option (Grid 12) := box27686_29_gram1769_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1769_run0_eq : (box27686_29_gram1768_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a1967186217621984061a5849381939173a65376536352537197319031403198409174978382735273807387a175a184a1a471a371)) = box27686_29_gram1769_run0 := by decide +kernel

private theorem box27686_29_gram1769_run : box27686_29_gram1768_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a1967186217621984061a5849381939173a65376536352537197319031403198409174978382735273807387a175a184a1a471a371) = box27686_29_gram1769_run0 :=
  box27686_29_gram1769_run0_eq

def box27686_29_gram1769 : Tree 12 := .close 32 0x826186b996b86175827387a1967186217621984061a5849381939173a65376536352537197319031403198409174978382735273807387a175a184a1a471a371
private theorem box27686_29_gram1769_checked : box27686_29_gram1769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1768_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1769_run (by decide +kernel)

private def box27686_29_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1768_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b8617598a38273807387a19671973186217621a94061a58193a653765391439043635253714031984043a782735273a07387a175a184a1a471a371))).map Grid.toRows)
private def box27686_29_gram1770_run0 : Option (Grid 12) := box27686_29_gram1770_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1770_run0_eq : (box27686_29_gram1768_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b8617598a38273807387a19671973186217621a94061a58193a653765391439043635253714031984043a782735273a07387a175a184a1a471a371)) = box27686_29_gram1770_run0 := by decide +kernel

private def box27686_29_gram1770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1770_run0.bind (run row27686Orientation.signs 6 0x608280726072768160818261))).map Grid.toRows)
private def box27686_29_gram1770_run32 : Option (Grid 12) := box27686_29_gram1770_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1770_run32_eq : (box27686_29_gram1770_run0.bind (run row27686Orientation.signs 6 0x608280726072768160818261)) = box27686_29_gram1770_run32 := by decide +kernel

private theorem box27686_29_gram1770_run : box27686_29_gram1768_right.bind (run row27686Orientation.signs 38 0x608280726072768160818261862186b996b8617598a38273807387a19671973186217621a94061a58193a653765391439043635253714031984043a782735273a07387a175a184a1a471a371) = box27686_29_gram1770_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x608280726072768160818261862186b996b8617598a38273807387a19671973186217621a94061a58193a653765391439043635253714031984043a782735273a07387a175a184a1a471a371 box27686_29_gram1770_run0_eq (box27686_29_gram1770_run32_eq)

def box27686_29_gram1770 : Tree 12 := .close 38 0x608280726072768160818261862186b996b8617598a38273807387a19671973186217621a94061a58193a653765391439043635253714031984043a782735273a07387a175a184a1a471a371
private theorem box27686_29_gram1770_checked : box27686_29_gram1770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1768_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1770_run (by decide +kernel)

def box27686_29_gram1768 : Tree 12 := .split 9 0x217332708193914363725371437170313270 1 10 (113703201419464) box27686_29_gram1769 box27686_29_gram1770
private theorem box27686_29_gram1768_checked : box27686_29_gram1768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1767_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1768_run box27686_29_gram1768_left_eq box27686_29_gram1768_right_eq box27686_29_gram1769_checked box27686_29_gram1770_checked

private def box27686_29_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1767_right.bind (run row27686Orientation.signs 10 0x8193217363723270765391436372537143717031))).map Grid.toRows)
private def box27686_29_gram1771_run0 : Option (Grid 12) := box27686_29_gram1771_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1771_run0_eq : (box27686_29_gram1767_right.bind (run row27686Orientation.signs 10 0x8193217363723270765391436372537143717031)) = box27686_29_gram1771_run0 := by decide +kernel

private theorem box27686_29_gram1771_run : box27686_29_gram1767_right.bind (run row27686Orientation.signs 10 0x8193217363723270765391436372537143717031) = box27686_29_gram1771_run0 :=
  box27686_29_gram1771_run0_eq

private def box27686_29_gram1771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1771_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1771_left : Option (Grid 12) := box27686_29_gram1771_leftRows.map Grid.ofRows
private theorem box27686_29_gram1771_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1771_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1771_left := by decide +kernel

private def box27686_29_gram1771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1771_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1771_right : Option (Grid 12) := box27686_29_gram1771_rightRows.map Grid.ofRows
private theorem box27686_29_gram1771_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1771_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1771_right := by decide +kernel

private def box27686_29_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1771_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b886756175827387a185a19671857186217621984061a5849381939173a6537653635253719731903140319174978382735273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_29_gram1772_run0 : Option (Grid 12) := box27686_29_gram1772_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1772_run0_eq : (box27686_29_gram1771_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b886756175827387a185a19671857186217621984061a5849381939173a6537653635253719731903140319174978382735273807387a175a184a1a471a371)) = box27686_29_gram1772_run0 := by decide +kernel

private def box27686_29_gram1772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1772_run0.bind (run row27686Orientation.signs 8 0x608280726072768160818261862186b9))).map Grid.toRows)
private def box27686_29_gram1772_run32 : Option (Grid 12) := box27686_29_gram1772_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1772_run32_eq : (box27686_29_gram1772_run0.bind (run row27686Orientation.signs 8 0x608280726072768160818261862186b9)) = box27686_29_gram1772_run32 := by decide +kernel

private theorem box27686_29_gram1772_run : box27686_29_gram1771_left.bind (run row27686Orientation.signs 40 0x608280726072768160818261862186b996b886756175827387a185a19671857186217621984061a5849381939173a6537653635253719731903140319174978382735273807387a175a184a1a471a371) = box27686_29_gram1772_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x608280726072768160818261862186b996b886756175827387a185a19671857186217621984061a5849381939173a6537653635253719731903140319174978382735273807387a175a184a1a471a371 box27686_29_gram1772_run0_eq (box27686_29_gram1772_run32_eq)

def box27686_29_gram1772 : Tree 12 := .close 40 0x608280726072768160818261862186b996b886756175827387a185a19671857186217621984061a5849381939173a6537653635253719731903140319174978382735273807387a175a184a1a471a371
private theorem box27686_29_gram1772_checked : box27686_29_gram1772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1771_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1772_run (by decide +kernel)

private def box27686_29_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1771_right.bind (run row27686Orientation.signs 29 0x98b696718621762196b86175973186217621984061a584938193a6537653914363525371403143a7978382735273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_29_gram1773_run0 : Option (Grid 12) := box27686_29_gram1773_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1773_run0_eq : (box27686_29_gram1771_right.bind (run row27686Orientation.signs 29 0x98b696718621762196b86175973186217621984061a584938193a6537653914363525371403143a7978382735273807387a175a184a1a471a371)) = box27686_29_gram1773_run0 := by decide +kernel

private theorem box27686_29_gram1773_run : box27686_29_gram1771_right.bind (run row27686Orientation.signs 29 0x98b696718621762196b86175973186217621984061a584938193a6537653914363525371403143a7978382735273807387a175a184a1a471a371) = box27686_29_gram1773_run0 :=
  box27686_29_gram1773_run0_eq

def box27686_29_gram1773 : Tree 12 := .close 29 0x98b696718621762196b86175973186217621984061a584938193a6537653914363525371403143a7978382735273807387a175a184a1a471a371
private theorem box27686_29_gram1773_checked : box27686_29_gram1773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1771_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1773_run (by decide +kernel)

def box27686_29_gram1771 : Tree 12 := .split 10 0x8193217363723270765391436372537143717031 1 10 (113703201419464) box27686_29_gram1772 box27686_29_gram1773
private theorem box27686_29_gram1771_checked : box27686_29_gram1771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1767_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1771_run box27686_29_gram1771_left_eq box27686_29_gram1771_right_eq box27686_29_gram1772_checked box27686_29_gram1773_checked

def box27686_29_gram1767 : Tree 12 := .split 22 0x9840807387a184a081939840849380734031984084a787a380a3a0739143a07287a175a1a471a37143717031 3 7 (74241901894555) box27686_29_gram1768 box27686_29_gram1771
private theorem box27686_29_gram1767_checked : box27686_29_gram1767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1765_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1767_run box27686_29_gram1767_left_eq box27686_29_gram1767_right_eq box27686_29_gram1768_checked box27686_29_gram1771_checked

def box27686_29_gram1765 : Tree 12 := .split 1 0x87a1 1 7 (-62419363790849) box27686_29_gram1766 box27686_29_gram1767
private theorem box27686_29_gram1765_checked : box27686_29_gram1765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1761_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1765_run box27686_29_gram1765_left_eq box27686_29_gram1765_right_eq box27686_29_gram1766_checked box27686_29_gram1767_checked

def box27686_29_gram1761 : Tree 12 := .split 8 0x403192304371327043a75073a3717031 1 10 (108078129635756) box27686_29_gram1762 box27686_29_gram1765
theorem box27686_29_gram1761_checked : box27686_29_gram1761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1760_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1761_run box27686_29_gram1761_left_eq box27686_29_gram1761_right_eq box27686_29_gram1762_checked box27686_29_gram1765_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
