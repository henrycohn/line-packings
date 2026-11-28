module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram676_run : box27686_1_gram675_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram675_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram675_left

private def box27686_1_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram675_left 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram676_left : Option (Grid 12) := box27686_1_gram676_leftRows.map Grid.ofRows
private theorem box27686_1_gram676_left_eq : splitChild? row27686Orientation.signs box27686_1_gram675_left 0 0 1 10 (132902723294452) false = box27686_1_gram676_left := by decide +kernel

private def box27686_1_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram675_left 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram676_right : Option (Grid 12) := box27686_1_gram676_rightRows.map Grid.ofRows
private theorem box27686_1_gram676_right_eq : splitChild? row27686Orientation.signs box27686_1_gram675_left 0 0 1 10 (132902723294452) true = box27686_1_gram676_right := by decide +kernel

private def box27686_1_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram676_left.bind (run row27686Orientation.signs 4 0x43a7a974a471a371))).map Grid.toRows)
private def box27686_1_gram677_run0 : Option (Grid 12) := box27686_1_gram677_run0Rows.map Grid.ofRows
private theorem box27686_1_gram677_run0_eq : (box27686_1_gram676_left.bind (run row27686Orientation.signs 4 0x43a7a974a471a371)) = box27686_1_gram677_run0 := by decide +kernel

private theorem box27686_1_gram677_run : box27686_1_gram676_left.bind (run row27686Orientation.signs 4 0x43a7a974a471a371) = box27686_1_gram677_run0 :=
  box27686_1_gram677_run0_eq

private def box27686_1_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram677_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram677_left : Option (Grid 12) := box27686_1_gram677_leftRows.map Grid.ofRows
private theorem box27686_1_gram677_left_eq : splitChild? row27686Orientation.signs box27686_1_gram677_run0 0 0 3 7 (70578587032875) false = box27686_1_gram677_left := by decide +kernel

private def box27686_1_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram677_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram677_right : Option (Grid 12) := box27686_1_gram677_rightRows.map Grid.ofRows
private theorem box27686_1_gram677_right_eq : splitChild? row27686Orientation.signs box27686_1_gram677_run0 0 0 3 7 (70578587032875) true = box27686_1_gram677_right := by decide +kernel

private def box27686_1_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram677_left.bind (run row27686Orientation.signs 5 0x4031923087a3a3714371))).map Grid.toRows)
private def box27686_1_gram678_run0 : Option (Grid 12) := box27686_1_gram678_run0Rows.map Grid.ofRows
private theorem box27686_1_gram678_run0_eq : (box27686_1_gram677_left.bind (run row27686Orientation.signs 5 0x4031923087a3a3714371)) = box27686_1_gram678_run0 := by decide +kernel

private theorem box27686_1_gram678_run : box27686_1_gram677_left.bind (run row27686Orientation.signs 5 0x4031923087a3a3714371) = box27686_1_gram678_run0 :=
  box27686_1_gram678_run0_eq

private def box27686_1_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram678_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram678_left : Option (Grid 12) := box27686_1_gram678_leftRows.map Grid.ofRows
private theorem box27686_1_gram678_left_eq : splitChild? row27686Orientation.signs box27686_1_gram678_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram678_left := by decide +kernel

private def box27686_1_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram678_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram678_right : Option (Grid 12) := box27686_1_gram678_rightRows.map Grid.ofRows
private theorem box27686_1_gram678_right_eq : splitChild? row27686Orientation.signs box27686_1_gram678_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram678_right := by decide +kernel

private def box27686_1_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram678_left.bind (run row27686Orientation.signs 32 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b78187419731903192a08490a980918032709840b39884a7a487a387a087b79470949174b19381939783807387a18741903198409140b39884a7917481939783807387a1874190319840914084938193a2739843847154715371403198a084a084903270a940984087a384938473a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram679_run0 : Option (Grid 12) := box27686_1_gram679_run0Rows.map Grid.ofRows
private theorem box27686_1_gram679_run0_eq : (box27686_1_gram678_left.bind (run row27686Orientation.signs 32 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b78187419731903192a08490a980918032709840b39884a7a487a387a087b79470949174b19381939783807387a18741903198409140b39884a7917481939783807387a1874190319840914084938193a2739843847154715371403198a084a084903270a940984087a384938473a07380739143a07287a175a1a471a37143717031)) = box27686_1_gram679_run0 := by decide +kernel

private def box27686_1_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram679_run0.bind (run row27686Orientation.signs 32 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b78187419731903192a08490a980918032709840b39884a7a487a387a087b79470949174b19381939783807387a18741903198409140b39884a79174819397838073))).map Grid.toRows)
private def box27686_1_gram679_run32 : Option (Grid 12) := box27686_1_gram679_run32Rows.map Grid.ofRows
private theorem box27686_1_gram679_run32_eq : (box27686_1_gram679_run0.bind (run row27686Orientation.signs 32 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b78187419731903192a08490a980918032709840b39884a7a487a387a087b79470949174b19381939783807387a18741903198409140b39884a79174819397838073)) = box27686_1_gram679_run32 := by decide +kernel

private def box27686_1_gram679_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram679_run32.bind (run row27686Orientation.signs 31 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b781))).map Grid.toRows)
private def box27686_1_gram679_run64 : Option (Grid 12) := box27686_1_gram679_run64Rows.map Grid.ofRows
private theorem box27686_1_gram679_run64_eq : (box27686_1_gram679_run32.bind (run row27686Orientation.signs 31 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b781)) = box27686_1_gram679_run64 := by decide +kernel

private theorem box27686_1_gram679_run : box27686_1_gram678_left.bind (run row27686Orientation.signs 95 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b78187419731903192a08490a980918032709840b39884a7a487a387a087b79470949174b19381939783807387a18741903198409140b39884a7917481939783807387a1874190319840914084938193a2739843847154715371403198a084a084903270a940984087a384938473a07380739143a07287a175a1a471a37143717031) = box27686_1_gram679_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b78187419731903192a08490a980918032709840b39884a7a487a387a087b79470949174b19381939783807387a18741903198409140b39884a7917481939783807387a1874190319840914084938193a2739843847154715371403198a084a084903270a940984087a384938473a07380739143a07287a175a1a471a37143717031 box27686_1_gram679_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b78187419731903192a08490a980918032709840b39884a7a487a387a087b79470949174b19381939783807387a18741903198409140b39884a79174819397838073 box27686_1_gram679_run32_eq (box27686_1_gram679_run64_eq))

def box27686_1_gram679 : Tree 12 := .close 95 0xb54353b2b562b3626352b481b281b5713270632063b9b398b19882a752b67094b1849174b2a381939783b573a27382735273917321739672607287a1b78187419731903192a08490a980918032709840b39884a7a487a387a087b79470949174b19381939783807387a18741903198409140b39884a7917481939783807387a1874190319840914084938193a2739843847154715371403198a084a084903270a940984087a384938473a07380739143a07287a175a1a471a37143717031
private theorem box27686_1_gram679_checked : box27686_1_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram679_run (by decide +kernel)

private def box27686_1_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram678_right.bind (run row27686Orientation.signs 32 0x719661759671762196b861a5a6218621984061a5a273827381732173a653765363528471874184a06320321084939783527381732173807353719731403198a03270a94087a3a07380739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram680_run0 : Option (Grid 12) := box27686_1_gram680_run0Rows.map Grid.ofRows
private theorem box27686_1_gram680_run0_eq : (box27686_1_gram678_right.bind (run row27686Orientation.signs 32 0x719661759671762196b861a5a6218621984061a5a273827381732173a653765363528471874184a06320321084939783527381732173807353719731403198a03270a94087a3a07380739143a072607287a175a1a471a37143717031)) = box27686_1_gram680_run0 := by decide +kernel

private def box27686_1_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram680_run0.bind (run row27686Orientation.signs 14 0x719661759671762196b861a5a6218621984061a5a273827381732173))).map Grid.toRows)
private def box27686_1_gram680_run32 : Option (Grid 12) := box27686_1_gram680_run32Rows.map Grid.ofRows
private theorem box27686_1_gram680_run32_eq : (box27686_1_gram680_run0.bind (run row27686Orientation.signs 14 0x719661759671762196b861a5a6218621984061a5a273827381732173)) = box27686_1_gram680_run32 := by decide +kernel

private theorem box27686_1_gram680_run : box27686_1_gram678_right.bind (run row27686Orientation.signs 46 0x719661759671762196b861a5a6218621984061a5a273827381732173a653765363528471874184a06320321084939783527381732173807353719731403198a03270a94087a3a07380739143a072607287a175a1a471a37143717031) = box27686_1_gram680_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x719661759671762196b861a5a6218621984061a5a273827381732173a653765363528471874184a06320321084939783527381732173807353719731403198a03270a94087a3a07380739143a072607287a175a1a471a37143717031 box27686_1_gram680_run0_eq (box27686_1_gram680_run32_eq)

def box27686_1_gram680 : Tree 12 := .close 46 0x719661759671762196b861a5a6218621984061a5a273827381732173a653765363528471874184a06320321084939783527381732173807353719731403198a03270a94087a3a07380739143a072607287a175a1a471a37143717031
private theorem box27686_1_gram680_checked : box27686_1_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram678_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram680_run (by decide +kernel)

def box27686_1_gram678 : Tree 12 := .split 5 0x4031923087a3a3714371 1 7 (-49772361584959) box27686_1_gram679 box27686_1_gram680
private theorem box27686_1_gram678_checked : box27686_1_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram677_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram678_run box27686_1_gram678_left_eq box27686_1_gram678_right_eq box27686_1_gram679_checked box27686_1_gram680_checked

private def box27686_1_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram677_right.bind (run row27686Orientation.signs 5 0x4031923087a3a3714371))).map Grid.toRows)
private def box27686_1_gram681_run0 : Option (Grid 12) := box27686_1_gram681_run0Rows.map Grid.ofRows
private theorem box27686_1_gram681_run0_eq : (box27686_1_gram677_right.bind (run row27686Orientation.signs 5 0x4031923087a3a3714371)) = box27686_1_gram681_run0 := by decide +kernel

private theorem box27686_1_gram681_run : box27686_1_gram677_right.bind (run row27686Orientation.signs 5 0x4031923087a3a3714371) = box27686_1_gram681_run0 :=
  box27686_1_gram681_run0_eq

private def box27686_1_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram681_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram681_left : Option (Grid 12) := box27686_1_gram681_leftRows.map Grid.ofRows
private theorem box27686_1_gram681_left_eq : splitChild? row27686Orientation.signs box27686_1_gram681_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram681_left := by decide +kernel

private def box27686_1_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram681_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram681_right : Option (Grid 12) := box27686_1_gram681_rightRows.map Grid.ofRows
private theorem box27686_1_gram681_right_eq : splitChild? row27686Orientation.signs box27686_1_gram681_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram681_right := by decide +kernel

private def box27686_1_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram681_left.bind (run row27686Orientation.signs 32 0x817487a18490984084a781939173807387a18091874190318490a4809180984084a7917481939783807387a1a481874184a09140849381939843403198a084a0a9408473a07380739143a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram682_run0 : Option (Grid 12) := box27686_1_gram682_run0Rows.map Grid.ofRows
private theorem box27686_1_gram682_run0_eq : (box27686_1_gram681_left.bind (run row27686Orientation.signs 32 0x817487a18490984084a781939173807387a18091874190318490a4809180984084a7917481939783807387a1a481874184a09140849381939843403198a084a0a9408473a07380739143a07287a1a471a37143717031)) = box27686_1_gram682_run0 := by decide +kernel

private def box27686_1_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram682_run0.bind (run row27686Orientation.signs 11 0x817487a18490984084a781939173807387a180918741))).map Grid.toRows)
private def box27686_1_gram682_run32 : Option (Grid 12) := box27686_1_gram682_run32Rows.map Grid.ofRows
private theorem box27686_1_gram682_run32_eq : (box27686_1_gram682_run0.bind (run row27686Orientation.signs 11 0x817487a18490984084a781939173807387a180918741)) = box27686_1_gram682_run32 := by decide +kernel

private theorem box27686_1_gram682_run : box27686_1_gram681_left.bind (run row27686Orientation.signs 43 0x817487a18490984084a781939173807387a18091874190318490a4809180984084a7917481939783807387a1a481874184a09140849381939843403198a084a0a9408473a07380739143a07287a1a471a37143717031) = box27686_1_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x817487a18490984084a781939173807387a18091874190318490a4809180984084a7917481939783807387a1a481874184a09140849381939843403198a084a0a9408473a07380739143a07287a1a471a37143717031 box27686_1_gram682_run0_eq (box27686_1_gram682_run32_eq)

def box27686_1_gram682 : Tree 12 := .close 43 0x817487a18490984084a781939173807387a18091874190318490a4809180984084a7917481939783807387a1a481874184a09140849381939843403198a084a0a9408473a07380739143a07287a1a471a37143717031
private theorem box27686_1_gram682_checked : box27686_1_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram682_run (by decide +kernel)

private def box27686_1_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram681_right.bind (run row27686Orientation.signs 32 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840b1849174b79381939783b1839173807387a184718741b398917481939783917387a198409174819397839173807387a1917481939783917387a1847191748193978387a19840819384a09840914063208493a2735273217380735371403198a084a03270a94084a787a3a07380739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram683_run0 : Option (Grid 12) := box27686_1_gram683_run0Rows.map Grid.ofRows
private theorem box27686_1_gram683_run0_eq : (box27686_1_gram681_right.bind (run row27686Orientation.signs 32 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840b1849174b79381939783b1839173807387a184718741b398917481939783917387a198409174819397839173807387a1917481939783917387a1847191748193978387a19840819384a09840914063208493a2735273217380735371403198a084a03270a94084a787a3a07380739143a072607287a175a1a471a37143717031)) = box27686_1_gram683_run0 := by decide +kernel

private def box27686_1_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram683_run0.bind (run row27686Orientation.signs 32 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840b1849174b79381939783b1839173807387a184718741b398917481939783917387a198409174819397839173807387a1917481939783917387a1847191748193))).map Grid.toRows)
private def box27686_1_gram683_run32 : Option (Grid 12) := box27686_1_gram683_run32Rows.map Grid.ofRows
private theorem box27686_1_gram683_run32_eq : (box27686_1_gram683_run0.bind (run row27686Orientation.signs 32 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840b1849174b79381939783b1839173807387a184718741b398917481939783917387a198409174819397839173807387a1917481939783917387a1847191748193)) = box27686_1_gram683_run32 := by decide +kernel

private def box27686_1_gram683_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram683_run32.bind (run row27686Orientation.signs 32 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840))).map Grid.toRows)
private def box27686_1_gram683_run64 : Option (Grid 12) := box27686_1_gram683_run64Rows.map Grid.ofRows
private theorem box27686_1_gram683_run64_eq : (box27686_1_gram683_run32.bind (run row27686Orientation.signs 32 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840)) = box27686_1_gram683_run64 := by decide +kernel

private def box27686_1_gram683_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram683_run64.bind (run row27686Orientation.signs 26 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840))).map Grid.toRows)
private def box27686_1_gram683_run96 : Option (Grid 12) := box27686_1_gram683_run96Rows.map Grid.ofRows
private theorem box27686_1_gram683_run96_eq : (box27686_1_gram683_run64.bind (run row27686Orientation.signs 26 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840)) = box27686_1_gram683_run96 := by decide +kernel

private theorem box27686_1_gram683_run : box27686_1_gram681_right.bind (run row27686Orientation.signs 122 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840b1849174b79381939783b1839173807387a184718741b398917481939783917387a198409174819397839173807387a1917481939783917387a1847191748193978387a19840819384a09840914063208493a2735273217380735371403198a084a03270a94084a787a3a07380739143a072607287a175a1a471a37143717031) = box27686_1_gram683_run96 :=
  run_from_eq row27686Orientation.signs 32 90 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840b1849174b79381939783b1839173807387a184718741b398917481939783917387a198409174819397839173807387a1917481939783917387a1847191748193978387a19840819384a09840914063208493a2735273217380735371403198a084a03270a94084a787a3a07380739143a072607287a175a1a471a37143717031 box27686_1_gram683_run0_eq (run_from_eq row27686Orientation.signs 32 58 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840b1849174b79381939783b1839173807387a184718741b398917481939783917387a198409174819397839173807387a1917481939783917387a1847191748193 box27686_1_gram683_run32_eq (run_from_eq row27686Orientation.signs 32 26 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840 box27686_1_gram683_run64_eq (box27686_1_gram683_run96_eq)))

def box27686_1_gram683 : Tree 12 := .close 122 0xb253b382b562b5328261862186b996b8b39882b652b686a561a5b265b2a381939173a65396726352b5718571973192a0a9809840b398b19852b69174b2a381939783b57382739173807387a1ba81b7818471874190319840b398b198b197b184917481939783917387a1b7818471973190319840b1849174b79381939783b1839173807387a184718741b398917481939783917387a198409174819397839173807387a1917481939783917387a1847191748193978387a19840819384a09840914063208493a2735273217380735371403198a084a03270a94084a787a3a07380739143a072607287a175a1a471a37143717031
private theorem box27686_1_gram683_checked : box27686_1_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram683_run (by decide +kernel)

def box27686_1_gram681 : Tree 12 := .split 5 0x4031923087a3a3714371 1 7 (-49772361584959) box27686_1_gram682 box27686_1_gram683
private theorem box27686_1_gram681_checked : box27686_1_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram677_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram681_run box27686_1_gram681_left_eq box27686_1_gram681_right_eq box27686_1_gram682_checked box27686_1_gram683_checked

def box27686_1_gram677 : Tree 12 := .split 4 0x43a7a974a471a371 3 7 (70578587032875) box27686_1_gram678 box27686_1_gram681
private theorem box27686_1_gram677_checked : box27686_1_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram676_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram677_run box27686_1_gram677_left_eq box27686_1_gram677_right_eq box27686_1_gram678_checked box27686_1_gram681_checked

private def box27686_1_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram676_right.bind (run row27686Orientation.signs 7 0x923061a54375957487a175a154a1))).map Grid.toRows)
private def box27686_1_gram684_run0 : Option (Grid 12) := box27686_1_gram684_run0Rows.map Grid.ofRows
private theorem box27686_1_gram684_run0_eq : (box27686_1_gram676_right.bind (run row27686Orientation.signs 7 0x923061a54375957487a175a154a1)) = box27686_1_gram684_run0 := by decide +kernel

private theorem box27686_1_gram684_run : box27686_1_gram676_right.bind (run row27686Orientation.signs 7 0x923061a54375957487a175a154a1) = box27686_1_gram684_run0 :=
  box27686_1_gram684_run0_eq

private def box27686_1_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram684_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram684_left : Option (Grid 12) := box27686_1_gram684_leftRows.map Grid.ofRows
private theorem box27686_1_gram684_left_eq : splitChild? row27686Orientation.signs box27686_1_gram684_run0 0 0 3 7 (70578587032875) false = box27686_1_gram684_left := by decide +kernel

private def box27686_1_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram684_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram684_right : Option (Grid 12) := box27686_1_gram684_rightRows.map Grid.ofRows
private theorem box27686_1_gram684_right_eq : splitChild? row27686Orientation.signs box27686_1_gram684_run0 0 0 3 7 (70578587032875) true = box27686_1_gram684_right := by decide +kernel

private def box27686_1_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram684_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_1_gram685_run0 : Option (Grid 12) := box27686_1_gram685_run0Rows.map Grid.ofRows
private theorem box27686_1_gram685_run0_eq : (box27686_1_gram684_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_1_gram685_run0 := by decide +kernel

private theorem box27686_1_gram685_run : box27686_1_gram684_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_1_gram685_run0 :=
  box27686_1_gram685_run0_eq

private def box27686_1_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram685_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram685_left : Option (Grid 12) := box27686_1_gram685_leftRows.map Grid.ofRows
private theorem box27686_1_gram685_left_eq : splitChild? row27686Orientation.signs box27686_1_gram685_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram685_left := by decide +kernel

private def box27686_1_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram685_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram685_right : Option (Grid 12) := box27686_1_gram685_rightRows.map Grid.ofRows
private theorem box27686_1_gram685_right_eq : splitChild? row27686Orientation.signs box27686_1_gram685_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram685_right := by decide +kernel

private def box27686_1_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram685_left.bind (run row27686Orientation.signs 32 0x76327681632132a0213086b963b9b39832a798b661a587a3a273a073a382a67196718261862186b96175827321739671762198a032a0a94061a59031a62161a5a2732173a65376536352973132a09840974091406320a2735273a05197319031503132a09140a2738073914353714031327084a743a787a3a0735073a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram686_run0 : Option (Grid 12) := box27686_1_gram686_run0Rows.map Grid.ofRows
private theorem box27686_1_gram686_run0_eq : (box27686_1_gram685_left.bind (run row27686Orientation.signs 32 0x76327681632132a0213086b963b9b39832a798b661a587a3a273a073a382a67196718261862186b96175827321739671762198a032a0a94061a59031a62161a5a2732173a65376536352973132a09840974091406320a2735273a05197319031503132a09140a2738073914353714031327084a743a787a3a0735073a072607275a1a471a37143717031)) = box27686_1_gram686_run0 := by decide +kernel

private def box27686_1_gram686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram686_run0.bind (run row27686Orientation.signs 32 0x76327681632132a0213086b963b9b39832a798b661a587a3a273a073a382a67196718261862186b96175827321739671762198a032a0a94061a59031a62161a5a2732173a65376536352))).map Grid.toRows)
private def box27686_1_gram686_run32 : Option (Grid 12) := box27686_1_gram686_run32Rows.map Grid.ofRows
private theorem box27686_1_gram686_run32_eq : (box27686_1_gram686_run0.bind (run row27686Orientation.signs 32 0x76327681632132a0213086b963b9b39832a798b661a587a3a273a073a382a67196718261862186b96175827321739671762198a032a0a94061a59031a62161a5a2732173a65376536352)) = box27686_1_gram686_run32 := by decide +kernel

private def box27686_1_gram686_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram686_run32.bind (run row27686Orientation.signs 5 0x76327681632132a02130))).map Grid.toRows)
private def box27686_1_gram686_run64 : Option (Grid 12) := box27686_1_gram686_run64Rows.map Grid.ofRows
private theorem box27686_1_gram686_run64_eq : (box27686_1_gram686_run32.bind (run row27686Orientation.signs 5 0x76327681632132a02130)) = box27686_1_gram686_run64 := by decide +kernel

private theorem box27686_1_gram686_run : box27686_1_gram685_left.bind (run row27686Orientation.signs 69 0x76327681632132a0213086b963b9b39832a798b661a587a3a273a073a382a67196718261862186b96175827321739671762198a032a0a94061a59031a62161a5a2732173a65376536352973132a09840974091406320a2735273a05197319031503132a09140a2738073914353714031327084a743a787a3a0735073a072607275a1a471a37143717031) = box27686_1_gram686_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x76327681632132a0213086b963b9b39832a798b661a587a3a273a073a382a67196718261862186b96175827321739671762198a032a0a94061a59031a62161a5a2732173a65376536352973132a09840974091406320a2735273a05197319031503132a09140a2738073914353714031327084a743a787a3a0735073a072607275a1a471a37143717031 box27686_1_gram686_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x76327681632132a0213086b963b9b39832a798b661a587a3a273a073a382a67196718261862186b96175827321739671762198a032a0a94061a59031a62161a5a2732173a65376536352 box27686_1_gram686_run32_eq (box27686_1_gram686_run64_eq))

def box27686_1_gram686 : Tree 12 := .close 69 0x76327681632132a0213086b963b9b39832a798b661a587a3a273a073a382a67196718261862186b96175827321739671762198a032a0a94061a59031a62161a5a2732173a65376536352973132a09840974091406320a2735273a05197319031503132a09140a2738073914353714031327084a743a787a3a0735073a072607275a1a471a37143717031
private theorem box27686_1_gram686_checked : box27686_1_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram685_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram686_run (by decide +kernel)

private def box27686_1_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram685_right.bind (run row27686Orientation.signs 32 0x90a898b6807396718671762161a587a32173a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a37263525371403132a063203210a27352732173a0739143a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_1_gram687_run0 : Option (Grid 12) := box27686_1_gram687_run0Rows.map Grid.ofRows
private theorem box27686_1_gram687_run0_eq : (box27686_1_gram685_right.bind (run row27686Orientation.signs 32 0x90a898b6807396718671762161a587a32173a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a37263525371403132a063203210a27352732173a0739143a072607275a1a471a371537143717031)) = box27686_1_gram687_run0 := by decide +kernel

private def box27686_1_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram687_run0.bind (run row27686Orientation.signs 12 0x90a898b6807396718671762161a587a32173a37270519731))).map Grid.toRows)
private def box27686_1_gram687_run32 : Option (Grid 12) := box27686_1_gram687_run32Rows.map Grid.ofRows
private theorem box27686_1_gram687_run32_eq : (box27686_1_gram687_run0.bind (run row27686Orientation.signs 12 0x90a898b6807396718671762161a587a32173a37270519731)) = box27686_1_gram687_run32 := by decide +kernel

private theorem box27686_1_gram687_run : box27686_1_gram685_right.bind (run row27686Orientation.signs 44 0x90a898b6807396718671762161a587a32173a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a37263525371403132a063203210a27352732173a0739143a072607275a1a471a371537143717031) = box27686_1_gram687_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x90a898b6807396718671762161a587a32173a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a37263525371403132a063203210a27352732173a0739143a072607275a1a471a371537143717031 box27686_1_gram687_run0_eq (box27686_1_gram687_run32_eq)

def box27686_1_gram687 : Tree 12 := .close 44 0x90a898b6807396718671762161a587a32173a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a37263525371403132a063203210a27352732173a0739143a072607275a1a471a371537143717031
private theorem box27686_1_gram687_checked : box27686_1_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram685_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram687_run (by decide +kernel)

def box27686_1_gram685 : Tree 12 := .split 2 0x32707031 1 7 (-49772361584959) box27686_1_gram686 box27686_1_gram687
private theorem box27686_1_gram685_checked : box27686_1_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram685_run box27686_1_gram685_left_eq box27686_1_gram685_right_eq box27686_1_gram686_checked box27686_1_gram687_checked

private def box27686_1_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram684_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_1_gram688_run0 : Option (Grid 12) := box27686_1_gram688_run0Rows.map Grid.ofRows
private theorem box27686_1_gram688_run0_eq : (box27686_1_gram684_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_1_gram688_run0 := by decide +kernel

private theorem box27686_1_gram688_run : box27686_1_gram684_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_1_gram688_run0 :=
  box27686_1_gram688_run0_eq

private def box27686_1_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram688_run0 0 0 1 7 (-49772361584959) false).map Grid.toRows)
private def box27686_1_gram688_left : Option (Grid 12) := box27686_1_gram688_leftRows.map Grid.ofRows
private theorem box27686_1_gram688_left_eq : splitChild? row27686Orientation.signs box27686_1_gram688_run0 0 0 1 7 (-49772361584959) false = box27686_1_gram688_left := by decide +kernel

private def box27686_1_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram688_run0 0 0 1 7 (-49772361584959) true).map Grid.toRows)
private def box27686_1_gram688_right : Option (Grid 12) := box27686_1_gram688_rightRows.map Grid.ofRows
private theorem box27686_1_gram688_right_eq : splitChild? row27686Orientation.signs box27686_1_gram688_run0 0 0 1 7 (-49772361584959) true = box27686_1_gram688_right := by decide +kernel

private def box27686_1_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram688_left.bind (run row27686Orientation.signs 26 0x84939840849384a0a9409840a05197415031217380739143904353714031327084a743a75043a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram689_run0 : Option (Grid 12) := box27686_1_gram689_run0Rows.map Grid.ofRows
private theorem box27686_1_gram689_run0_eq : (box27686_1_gram688_left.bind (run row27686Orientation.signs 26 0x84939840849384a0a9409840a05197415031217380739143904353714031327084a743a75043a072607275a1a471a37143717031)) = box27686_1_gram689_run0 := by decide +kernel

private theorem box27686_1_gram689_run : box27686_1_gram688_left.bind (run row27686Orientation.signs 26 0x84939840849384a0a9409840a05197415031217380739143904353714031327084a743a75043a072607275a1a471a37143717031) = box27686_1_gram689_run0 :=
  box27686_1_gram689_run0_eq

private def box27686_1_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram689_run0 0 0 1 10 (144778489252951) false).map Grid.toRows)
private def box27686_1_gram689_left : Option (Grid 12) := box27686_1_gram689_leftRows.map Grid.ofRows
private theorem box27686_1_gram689_left_eq : splitChild? row27686Orientation.signs box27686_1_gram689_run0 0 0 1 10 (144778489252951) false = box27686_1_gram689_left := by decide +kernel

private def box27686_1_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram689_run0 0 0 1 10 (144778489252951) true).map Grid.toRows)
private def box27686_1_gram689_right : Option (Grid 12) := box27686_1_gram689_rightRows.map Grid.ofRows
private theorem box27686_1_gram689_right_eq : splitChild? row27686Orientation.signs box27686_1_gram689_run0 0 0 1 10 (144778489252951) true = box27686_1_gram689_right := by decide +kernel

private def box27686_1_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram689_left.bind (run row27686Orientation.signs 32 0x826121a086b996b861a598a381938273967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376929672537187414031a62198a084a092a032a043a721a797a387a380a3a983a27375a1a471a371))).map Grid.toRows)
private def box27686_1_gram690_run0 : Option (Grid 12) := box27686_1_gram690_run0Rows.map Grid.ofRows
private theorem box27686_1_gram690_run0_eq : (box27686_1_gram689_left.bind (run row27686Orientation.signs 32 0x826121a086b996b861a598a381938273967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376929672537187414031a62198a084a092a032a043a721a797a387a380a3a983a27375a1a471a371)) = box27686_1_gram690_run0 := by decide +kernel

private def box27686_1_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram690_run0.bind (run row27686Orientation.signs 19 0x826121a086b996b861a598a381938273967287a1a0515031a621862192a032a0a94098409740))).map Grid.toRows)
private def box27686_1_gram690_run32 : Option (Grid 12) := box27686_1_gram690_run32Rows.map Grid.ofRows
private theorem box27686_1_gram690_run32_eq : (box27686_1_gram690_run0.bind (run row27686Orientation.signs 19 0x826121a086b996b861a598a381938273967287a1a0515031a621862192a032a0a94098409740)) = box27686_1_gram690_run32 := by decide +kernel

private theorem box27686_1_gram690_run : box27686_1_gram689_left.bind (run row27686Orientation.signs 51 0x826121a086b996b861a598a381938273967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376929672537187414031a62198a084a092a032a043a721a797a387a380a3a983a27375a1a471a371) = box27686_1_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x826121a086b996b861a598a381938273967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376929672537187414031a62198a084a092a032a043a721a797a387a380a3a983a27375a1a471a371 box27686_1_gram690_run0_eq (box27686_1_gram690_run32_eq)

def box27686_1_gram690 : Tree 12 := .close 51 0x826121a086b996b861a598a381938273967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376929672537187414031a62198a084a092a032a043a721a797a387a380a3a983a27375a1a471a371
private theorem box27686_1_gram690_checked : box27686_1_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram690_run (by decide +kernel)

private def box27686_1_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram689_right.bind (run row27686Orientation.signs 32 0x81628132826186b996a561a596a382a3a983a2738273a37263529571a621632198a096a032a0a940974021306320321032a721a761a5a67587a390a380a3a983a273527375a1a471a371a051))).map Grid.toRows)
private def box27686_1_gram691_run0 : Option (Grid 12) := box27686_1_gram691_run0Rows.map Grid.ofRows
private theorem box27686_1_gram691_run0_eq : (box27686_1_gram689_right.bind (run row27686Orientation.signs 32 0x81628132826186b996a561a596a382a3a983a2738273a37263529571a621632198a096a032a0a940974021306320321032a721a761a5a67587a390a380a3a983a273527375a1a471a371a051)) = box27686_1_gram691_run0 := by decide +kernel

private def box27686_1_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram691_run0.bind (run row27686Orientation.signs 6 0x81628132826186b996a561a5))).map Grid.toRows)
private def box27686_1_gram691_run32 : Option (Grid 12) := box27686_1_gram691_run32Rows.map Grid.ofRows
private theorem box27686_1_gram691_run32_eq : (box27686_1_gram691_run0.bind (run row27686Orientation.signs 6 0x81628132826186b996a561a5)) = box27686_1_gram691_run32 := by decide +kernel

private theorem box27686_1_gram691_run : box27686_1_gram689_right.bind (run row27686Orientation.signs 38 0x81628132826186b996a561a596a382a3a983a2738273a37263529571a621632198a096a032a0a940974021306320321032a721a761a5a67587a390a380a3a983a273527375a1a471a371a051) = box27686_1_gram691_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81628132826186b996a561a596a382a3a983a2738273a37263529571a621632198a096a032a0a940974021306320321032a721a761a5a67587a390a380a3a983a273527375a1a471a371a051 box27686_1_gram691_run0_eq (box27686_1_gram691_run32_eq)

def box27686_1_gram691 : Tree 12 := .close 38 0x81628132826186b996a561a596a382a3a983a2738273a37263529571a621632198a096a032a0a940974021306320321032a721a761a5a67587a390a380a3a983a273527375a1a471a371a051
private theorem box27686_1_gram691_checked : box27686_1_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram691_run (by decide +kernel)

def box27686_1_gram689 : Tree 12 := .split 26 0x84939840849384a0a9409840a05197415031217380739143904353714031327084a743a75043a072607275a1a471a37143717031 1 10 (144778489252951) box27686_1_gram690 box27686_1_gram691
private theorem box27686_1_gram689_checked : box27686_1_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram689_run box27686_1_gram689_left_eq box27686_1_gram689_right_eq box27686_1_gram690_checked box27686_1_gram691_checked

private def box27686_1_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram688_right.bind (run row27686Orientation.signs 32 0x409898b68073967186718471762198a084a0a94061a587a380a3a372a05197415031a62132a0213084a721a7a2735073a3725371403132a032a7a273a0739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram692_run0 : Option (Grid 12) := box27686_1_gram692_run0Rows.map Grid.ofRows
private theorem box27686_1_gram692_run0_eq : (box27686_1_gram688_right.bind (run row27686Orientation.signs 32 0x409898b68073967186718471762198a084a0a94061a587a380a3a372a05197415031a62132a0213084a721a7a2735073a3725371403132a032a7a273a0739143a07287a175a1a471a37143717031)) = box27686_1_gram692_run0 := by decide +kernel

private def box27686_1_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram692_run0.bind (run row27686Orientation.signs 7 0x409898b680739671867184717621))).map Grid.toRows)
private def box27686_1_gram692_run32 : Option (Grid 12) := box27686_1_gram692_run32Rows.map Grid.ofRows
private theorem box27686_1_gram692_run32_eq : (box27686_1_gram692_run0.bind (run row27686Orientation.signs 7 0x409898b680739671867184717621)) = box27686_1_gram692_run32 := by decide +kernel

private theorem box27686_1_gram692_run : box27686_1_gram688_right.bind (run row27686Orientation.signs 39 0x409898b68073967186718471762198a084a0a94061a587a380a3a372a05197415031a62132a0213084a721a7a2735073a3725371403132a032a7a273a0739143a07287a175a1a471a37143717031) = box27686_1_gram692_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b68073967186718471762198a084a0a94061a587a380a3a372a05197415031a62132a0213084a721a7a2735073a3725371403132a032a7a273a0739143a07287a175a1a471a37143717031 box27686_1_gram692_run0_eq (box27686_1_gram692_run32_eq)

def box27686_1_gram692 : Tree 12 := .close 39 0x409898b68073967186718471762198a084a0a94061a587a380a3a372a05197415031a62132a0213084a721a7a2735073a3725371403132a032a7a273a0739143a07287a175a1a471a37143717031
private theorem box27686_1_gram692_checked : box27686_1_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram688_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram692_run (by decide +kernel)

def box27686_1_gram688 : Tree 12 := .split 2 0x32707031 1 7 (-49772361584959) box27686_1_gram689 box27686_1_gram692
private theorem box27686_1_gram688_checked : box27686_1_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram688_run box27686_1_gram688_left_eq box27686_1_gram688_right_eq box27686_1_gram689_checked box27686_1_gram692_checked

def box27686_1_gram684 : Tree 12 := .split 7 0x923061a54375957487a175a154a1 3 7 (70578587032875) box27686_1_gram685 box27686_1_gram688
private theorem box27686_1_gram684_checked : box27686_1_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram676_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram684_run box27686_1_gram684_left_eq box27686_1_gram684_right_eq box27686_1_gram685_checked box27686_1_gram688_checked

def box27686_1_gram676 : Tree 12 := .split 0 0x0 1 10 (132902723294452) box27686_1_gram677 box27686_1_gram684
theorem box27686_1_gram676_checked : box27686_1_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram675_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram676_run box27686_1_gram676_left_eq box27686_1_gram676_right_eq box27686_1_gram677_checked box27686_1_gram684_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
